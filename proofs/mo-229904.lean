import OMAStatements.S_mo_229904
import Mathlib

open OMA.S_mo_229904 in
theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 2 5 (by norm_num)
    have h2 := congrFun (congrFun h1 0) 1
    simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] at h2
    norm_num at h2
  · intro a b c hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> (try ring)
