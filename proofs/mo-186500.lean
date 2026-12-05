import OMAStatements.S_mo_186500
import Mathlib

open OMA.S_mo_186500 in
theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  have hA : A.transpose = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.transpose = B := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨hA, hB, ?_, ?_, ?_, ?_⟩
  · simp [A, Matrix.det_fin_two]
  · simp [B, Matrix.det_fin_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [B] at this
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this

