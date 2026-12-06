import OMAStatements.S_mo_106899
import Mathlib

open OMA.S_mo_106899 in
theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [liftA]
    rcases h with h | ⟨rfl, h⟩
    · have : ¬ (i = j) := ne_of_gt h
      have h2 : ¬ (i = 0 ∧ j = 1) := by
        rintro ⟨rfl, rfl⟩; exact absurd h (by simp)
      simp [this, h2]
    · simp [h.ne']
  · rintro ⟨i, a⟩
    simp [liftA]
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [liftB]
    rcases h with h | ⟨rfl, h⟩
    · have : ¬ (i = j) := ne_of_gt h
      have h2 : ¬ (i = 1 ∧ j = 2) := by
        rintro ⟨rfl, rfl⟩; exact absurd h (by simp)
      simp [this, h2]
    · simp [h.ne']
  · rintro ⟨i, a⟩
    simp [liftB]
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, liftA, liftB, Fintype.sum_prod_type, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
