import OMAStatements.S_arxiv_1805_04219

namespace Fab4AV
open OMA.S_arxiv_1805_04219

universe u v

variable {L : Type v} {X : Type u}

theorem ultra_ext [Lattice L] [OrderBot L] (d d' : Ultra L X)
    (h : ∀ x y, d.dist x y = d'.dist x y) : d = d' := by
  cases d with
  | mk dist _ _ _ =>
    cases d' with
    | mk dist' _ _ _ =>
      have : dist = dist' := by
        funext x y
        exact h x y
      subst this
      rfl

theorem eqf_ext [Lattice L] [BoundedOrder L] (r r' : EqFamily L X)
    (h : ∀ a x y, r.rel a x y ↔ r'.rel a x y) : r = r' := by
  cases r with
  | mk rel _ _ _ =>
    cases r' with
    | mk rel' _ _ _ =>
      have : rel = rel' := by
        funext a
        exact Setoid.ext (h a)
      subst this
      rfl

def fwd [Lattice L] [BoundedOrder L] (d : Ultra L X) : EqFamily L X where
  rel a :=
    { r := fun x y => d.dist x y ≤ a
      iseqv :=
        { refl := fun x => by
            have := (d.zero_iff x x).2 rfl
            rw [this]
            exact bot_le
          symm := fun {x y} h => by
            rw [d.symm y x]
            exact h
          trans := fun {x y z} h1 h2 => le_trans (d.triangle x y z) (sup_le h1 h2) } }
  meet_rel a b := by
    apply Setoid.ext
    intro x y
    exact le_inf_iff
  bot_rel := by
    apply Setoid.ext
    intro x y
    show d.dist x y ≤ ⊥ ↔ x = y
    rw [le_bot_iff]
    exact d.zero_iff x y
  top_rel := by
    apply Setoid.ext
    intro x y
    show d.dist x y ≤ ⊤ ↔ True
    simp

theorem fwd_rel [Lattice L] [BoundedOrder L] (d : Ultra L X) (a : L) (x y : X) :
    (fwd d).rel a x y ↔ d.dist x y ≤ a := Iff.rfl

theorem rel_mono [Lattice L] [BoundedOrder L] (r : EqFamily L X) {a b : L} (h : a ≤ b)
    {x y : X} (hr : r.rel a x y) : r.rel b x y := by
  have h1 : r.rel (a ⊓ b) x y := by
    rw [inf_eq_left.2 h]
    exact hr
  rw [r.meet_rel] at h1
  exact h1.2

theorem rel_finset_inf [Lattice L] [BoundedOrder L] (r : EqFamily L X) (s : Finset L)
    (x y : X) (h : ∀ a ∈ s, r.rel a x y) : r.rel (s.inf id) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, r.top_rel]
    trivial
  | insert a s ha ih =>
    rw [Finset.inf_insert, r.meet_rel]
    exact ⟨h a (Finset.mem_insert_self a s),
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb))⟩

noncomputable def bdist [Lattice L] [BoundedOrder L] [Finite L] (r : EqFamily L X)
    (x y : X) : L :=
  ((Set.toFinite {a : L | r.rel a x y}).toFinset).inf id

theorem bdist_le_iff [Lattice L] [BoundedOrder L] [Finite L] (r : EqFamily L X)
    (x y : X) (a : L) : bdist r x y ≤ a ↔ r.rel a x y := by
  constructor
  · intro h
    refine rel_mono r h ?_
    apply rel_finset_inf
    intro b hb
    rw [Set.Finite.mem_toFinset] at hb
    exact hb
  · intro h
    have : a ∈ (Set.toFinite {a : L | r.rel a x y}).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact h
    exact Finset.inf_le (f := id) this

noncomputable def bwd [Lattice L] [BoundedOrder L] [Finite L] (r : EqFamily L X) :
    Ultra L X where
  dist := bdist r
  zero_iff x y := by
    rw [← le_bot_iff, bdist_le_iff, r.bot_rel]
    exact Iff.rfl
  symm x y := by
    apply le_antisymm
    · rw [bdist_le_iff]
      exact (r.rel _).symm ((bdist_le_iff r y x _).1 le_rfl)
    · rw [bdist_le_iff]
      exact (r.rel _).symm ((bdist_le_iff r x y _).1 le_rfl)
  triangle x y z := by
    rw [bdist_le_iff]
    exact (r.rel _).trans ((bdist_le_iff r x y _).1 le_sup_left)
      ((bdist_le_iff r y z _).1 le_sup_right)

noncomputable def eqv [Lattice L] [BoundedOrder L] [Finite L] (X : Type u) :
    Ultra L X ≃ EqFamily L X where
  toFun := fwd
  invFun := bwd
  left_inv d := by
    apply ultra_ext
    intro x y
    apply le_antisymm
    · exact (bdist_le_iff (fwd d) x y _).2 ((fwd_rel d _ x y).2 le_rfl)
    · exact (fwd_rel d _ x y).1 ((bdist_le_iff (fwd d) x y _).1 le_rfl)
  right_inv r := by
    apply eqf_ext
    intro a x y
    rw [fwd_rel]
    exact bdist_le_iff r x y a

end Fab4AV

open Fab4AV OMA.S_arxiv_1805_04219 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  refine ⟨fun X => eqv X, ?_, ?_⟩
  · intro X d a x y
    exact Iff.rfl
  · intro X Y d d' S f
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have h1 : d'.dist (f x) (f y) = ⊥ := (d'.zero_iff _ _).2 hxy
        rw [h x y] at h1
        exact Subtype.ext ((d.zero_iff _ _).1 h1)
      · intro a x y
        show d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
        rw [h x y]
    · rintro ⟨_, h⟩ x y
      have h' : ∀ a, d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a := fun a => h a x y
      exact le_antisymm ((h' _).1 le_rfl) ((h' _).2 le_rfl)
