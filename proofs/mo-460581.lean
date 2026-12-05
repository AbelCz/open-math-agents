import OMAStatements.S_mo_460581
import Mathlib

open OMA.S_mo_460581 in
theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] 
    · linear_combination (a^2) * h
    · linear_combination (a*b) * h
    · linear_combination (a*b) * h
    · linear_combination (b^2) * h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.transpose_apply]
  · rw [hP, hP, sub_self]
  · intro v
    simp only [Fin.sum_univ_two, P]
    simp
    nlinarith [sq_nonneg (a * v 0 + b * v 1)]
