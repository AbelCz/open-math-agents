import OMAStatements.S_arxiv_2003_08703
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2003_08703 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_08703.main := by
  intro R _ τ hτ h5
  refine ⟨?_, ?_⟩
  · have e1 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
    have e2 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
    have f10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
    have f11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
    have f12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
    have f20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
    have f21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
    have f22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
    have f30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
    have f31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
    have f32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
    unfold gram
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, f10, f11, f12, f20, f21, f22, f30, f31, f32]
    linear_combination (4 * τ ^ 2 - 4 * τ - 8) * hτ
  · refine ⟨!![1, 0, τ, -2; 0, 0, 2 * τ - 1, 0; 0, 1, -2, τ; 0, 0, 0, 1 - 2 * τ], ?_, ?_⟩
    · have : (!![1, 0, τ, -2; 0, 0, 2 * τ - 1, 0; 0, 1, -2, τ; 0, 0, 0, 1 - 2 * τ] :
          Matrix (Fin 4) (Fin 4) R).det = 5 := by
        have f10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
        have f11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
        have f12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
        have f20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
        have f21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
        have f22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
        have f30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
        have f31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
        have f32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
        rw [Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_succ, Matrix.det_fin_three, f10, f11, f12, f20, f21, f22, f30, f31, f32]
        linear_combination 4 * hτ
      rw [this]; exact h5
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, gram, blocks, Matrix.transpose_apply] <;>
        first
        | ring1
        | linear_combination (3 : R) * hτ
        | linear_combination (-3 : R) * hτ
        | linear_combination (-2 : R) * hτ
        | linear_combination (2 : R) * hτ
        | linear_combination (τ - 1) * hτ
        | linear_combination (1 - τ) * hτ
