import OMAStatements.S_arxiv_2105_04147

namespace Fab4AP
open OMA.S_arxiv_2105_04147

def P (x : Set (List Bool) × Set (List Bool) × Set (List Bool)) : Prop :=
  Disjoint x.2.1 x.1 ∧ Disjoint x.2.2 x.1 ∧ (x.2.1 ⊆ x.2.2 ∨ x.2.2 ⊆ x.2.1)

theorem rec_inv {α : Type} (Q : α → Prop) (base : α) (step : ℕ → α → α) (h0 : Q base)
    (hs : ∀ j x, Q x → Q (step j x)) : ∀ i : ℕ, Q (Nat.rec base step i) := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => exact hs i _ ih

theorem disj (S S' : Set (List Bool)) : Disjoint (addBit false S) (addBit true S') := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩
  simp at hb

theorem chain_step (ab ba bb : Set (List Bool)) (c1 c2 : Prop) {_ : Decidable c1} {_ : Decidable c2}
    (h : ab ⊆ ba ∨ ba ⊆ ab) :
    addBit false (if c1 then ab else ba ∪ bb) ⊆ addBit false (if c2 then ba else ab ∪ bb) ∨
    addBit false (if c2 then ba else ab ∪ bb) ⊆ addBit false (if c1 then ab else ba ∪ bb) := by
  have key : (if c1 then ab else ba ∪ bb) ⊆ (if c2 then ba else ab ∪ bb) ∨
      (if c2 then ba else ab ∪ bb) ⊆ (if c1 then ab else ba ∪ bb) := by
    split_ifs
    · exact h
    · exact Or.inl Set.subset_union_left
    · exact Or.inr Set.subset_union_left
    · exact h.elim (fun h => Or.inr (Set.union_subset_union_left bb h))
        (fun h => Or.inl (Set.union_subset_union_left bb h))
  exact key.imp (fun h => Set.image_mono h) (fun h => Set.image_mono h)

theorem key (ℓ : ℕ) (F : ℕ → Letter × Letter) (i : ℕ) : P (partialWeights ℓ F i) := by
  unfold partialWeights
  refine rec_inv P _ _ ?_ ?_ i
  · refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp
  · rintro j ⟨bb, ab, ba⟩ ⟨h1, h2, h3⟩
    exact ⟨disj _ _, disj _ _, chain_step ab ba bb _ _ h3⟩

end Fab4AP

open Fab4AP OMA.S_arxiv_2105_04147 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F _ i _
  have h := key ℓ F i
  revert h
  generalize partialWeights ℓ F i = x
  rcases x with ⟨bb, ab, ba⟩
  exact id
