import OMAStatements.S_mo_255281
import Mathlib

open scoped Matrix

namespace Son255281

lemma inc_apply {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i, j) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ => s(i, j)) (fun j _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ _ _ j₂ _ _ h
    have := Sym2.congr_right.1 h
    exact this
  · intro e _ he
    have he1 : G.incMatrix ℝ i e ≠ 0 := left_ne_zero_of_mul he
    have hmem : e ∈ G.incidenceSet i := by
      by_contra h
      exact he1 (G.incMatrix_of_notMem_incidenceSet h)
    obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 hmem.2
    refine ⟨j, Finset.mem_univ _, ?_, rfl⟩
    intro h0
    apply he
    rw [h0, mul_zero]
  · intro j _ hj
    have hedge : s(i, j) ∈ G.edgeSet := by
      by_contra h
      exact hj (ha _ h)
    have : s(i, j) ∈ G.incidenceSet i := ⟨hedge, Sym2.mem_mk_left _ _⟩
    rw [G.incMatrix_of_mem_incidenceSet this, one_mul]

end Son255281

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  classical
  have hrow : ∀ (a : {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0}) i,
      ∑ j, a.1 s(i, j) = 0 := by
    intro a i
    rw [← Son255281.inc_apply G a.1 a.2.1 i, a.2.2]
    rfl
  refine ⟨
    { toFun := fun a => ⟨fun i j => a.1 s(i, j),
        fun i j => by simp [Sym2.eq_swap],
        fun i j hij => a.2.1 _ (by simpa using hij),
        hrow a,
        fun j => by
          have := hrow a j
          simpa [Sym2.eq_swap] using this⟩
      invFun := fun b => ⟨Sym2.lift ⟨fun i j => b.1 i j, fun i j => b.2.1 i j⟩,
        by
          intro v hv
          induction v using Sym2.ind with
          | h i j =>
            exact b.2.2.1 i j (by simpa using hv),
        by
          funext i
          rw [Son255281.inc_apply G _ ?_ i]
          · simpa using b.2.2.2.1 i
          · intro v hv
            induction v using Sym2.ind with
            | h i j =>
              exact b.2.2.1 i j (by simpa using hv)⟩
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
  · rintro ⟨a, ha⟩
    apply Subtype.ext
    funext s
    induction s using Sym2.ind with
    | h i j => rfl
  · rintro ⟨b, hb⟩
    apply Subtype.ext
    rfl
  · intro a i j
    rfl
