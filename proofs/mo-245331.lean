import OMAStatements.S_mo_245331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  have hstar : star (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hsum : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] + 1 = !![2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = !![1/2, 0; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * star !![0, 1; 0, 0] + 1) := by
    rw [hstar, hsum, Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  have h1 := h !![0, 1; 0, 0] hu
  rw [hstar, hsum, hinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h1
  have h2 := congrFun (congrFun h1.2.2.2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
