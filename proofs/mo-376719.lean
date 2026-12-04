import OMAStatements.S_mo_376719
import Mathlib

open OMA.S_mo_376719 in
theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : bracket E F = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bracket, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hEF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eta, E]
  · simp [eta, F]
  · simp [eta, H]
  · rw [hEF]; simp [eta, H]
  · simp [eta, bracket, E, H, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [eta, bracket, F, H, Matrix.mul_apply, Fin.sum_univ_two]
