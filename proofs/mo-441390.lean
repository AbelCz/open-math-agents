import OMAStatements.S_mo_441390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2 A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp [A, B, Binv, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  · simp [A, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    linear_combination (-2) * h1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h2 | linear_combination (-1) * h2
