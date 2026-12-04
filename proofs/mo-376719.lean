import OMAStatements.S_mo_376719
import Mathlib

open OMA.S_mo_376719 in
theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have h : bracket E F = H := by
    unfold bracket E F H
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eta, E]
  · simp [eta, F]
  · simp [eta, H]
  · rw [h]; simp [eta, H]
  · simp [eta, bracket, H, E, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [eta, bracket, H, F, Matrix.mul_apply, Fin.sum_univ_two]
