import OMAStatements.S_arxiv_2302_04976
import Mathlib

open OMA.S_arxiv_2302_04976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hasym htot hRP
  have aux : ∀ (α : Type) [Fintype α] (s : α → α → Prop) (hs : IsLinearOrder α s) (k : ℕ)
      (h : Fintype.card α = k),
      ∃ e : α ≃ Fin k, ∀ a b : α, (s a b ∧ ¬ s b a) ↔ e a < e b := by
    intro α _ s hs k h
    let inst : LinearOrder α :=
      { le := s
        le_refl := hs.1.1.1.1
        le_trans := hs.1.1.2.1
        le_antisymm := hs.1.2.1
        le_total := hs.2.1
        toDecidableLE := Classical.decRel _ }
    refine ⟨(monoEquivOfFin α h).symm.toEquiv, fun a b => ?_⟩
    have h1 : (s a b ∧ ¬ s b a) ↔ a < b := (lt_iff_le_not_ge (a := a) (b := b)).symm
    rw [h1]
    exact ((monoEquivOfFin α h).symm.lt_iff_lt).symm
  obtain ⟨hRirr, hRtr⟩ := hR
  obtain ⟨hPirr, hPtr⟩ := hP
  have hPne : ∀ {i j}, P i j → i ≠ j := by
    intro i j h e; subst e; exact hPirr i h
  let Q : Fin n → Fin n → Prop := fun i j => R i j ∨ (P i j ∧ ¬ P j i)
  have hQirr : ∀ i, ¬ Q i i := by
    intro i h
    rcases h with h | h
    · exact hRirr i h
    · exact hPirr i h.1
  have hQtr : ∀ i j k, Q i j → Q j k → Q i k := by
    intro i j k h1 h2
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · left
      have hik : i ≠ k := by rintro rfl; exact hasym h1 h2
      exact hRtr hik h1 h2
    · right
      have p1 := hRP h1
      have hik : i ≠ k := by rintro rfl; exact h2' p1
      exact ⟨hPtr hik p1 h2, fun h => h2' (hPtr (hPne h2).symm h p1)⟩
    · right
      have p2 := hRP h2
      have hik : i ≠ k := by rintro rfl; exact h1' p2
      exact ⟨hPtr hik h1 p2, fun h => h1' (hPtr (hPne h1).symm p2 h)⟩
    · right
      have hik : i ≠ k := by rintro rfl; exact h1' h2
      exact ⟨hPtr hik h1 h2, fun h => h2' (hPtr (hPne h2).symm h h1)⟩
  let le : Fin n → Fin n → Prop := fun i j => i = j ∨ Q i j
  have hpo : IsPartialOrder (Fin n) le :=
    { refl := fun i => Or.inl rfl
      trans := by
        intro i j k h1 h2
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (hQtr _ _ _ h1 h2)
      antisymm := by
        intro i j h1 h2
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · exact absurd (hQtr _ _ _ h1 h2) (hQirr i) }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder le
  obtain ⟨w, hw⟩ := aux (Fin n) s hs n (Fintype.card_fin n)
  have hQw : ∀ i j, Q i j → w i < w j := by
    intro i j h
    rw [← hw]
    have h1 : s i j := hle i j (Or.inr h)
    have h2 : ¬ s j i := by
      intro h2
      have : i = j := hs.1.2.1 i j h1 h2
      subst this
      exact hQirr i h
    exact ⟨h1, h2⟩
  refine ⟨w, fun i j h => hQw i j (Or.inl h), ?_⟩
  intro i j hij
  by_contra hP
  have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have hji : P j i := (htot hne).resolve_left hP
  exact lt_asymm hij (hQw j i (Or.inr ⟨hji, hP⟩))
