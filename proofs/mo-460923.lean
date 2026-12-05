import OMAStatements.S_mo_460923
import Mathlib

open Polynomial OMA.S_mo_460923

theorem sumlog (P : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ)
    (h : P.charpoly = (X - C x) * (X - C y)) :
    ((P.charpoly.roots.map (fun t => (Real.log t)^2)).sum) = (Real.log x)^2 + (Real.log y)^2 := by
  rw [h, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)),
    roots_X_sub_C, roots_X_sub_C]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3/2; 0, 1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![9/5, 0; 0, 5/9]
  have hA : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hMd : M.det = 1 := by simp [M, Matrix.det_fin_two]
  have hMp : M.PosDef := by
    have : M = Matrix.diagonal ![9/5, 5/9] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    rw [this, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have key := h 2 A M hA ⟨hMp, hMd⟩
  have hMinv : M⁻¹ = !![5/9, 0; 0, 9/5] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAt : A.transpose = !![1, 0; 3/2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have P1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (A * 1 * A.transpose) = !![13/4, 3/2; 3/2, 1] := by
    rw [hAt, inv_one, Matrix.one_mul, Matrix.mul_one]
    simp only [A, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have P2 : M⁻¹ * (A * M * A.transpose) = !![61/36, 25/54; 3/2, 1] := by
    rw [hMinv, hAt]
    simp only [A, M, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have c1 : (!![13/4, 3/2; 3/2, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C 4) * (X - C (1/4)) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
    have e1 : (C (4 : ℝ) + C (1/4) : ℝ[X]) = C (17/4) := by rw [← C_add]; norm_num
    have e2 : (C (4 : ℝ) * C (1/4) : ℝ[X]) = C 1 := by rw [← C_mul]; norm_num
    have : (X - C (4:ℝ)) * (X - C (1/4)) = X ^ 2 - (C 4 + C (1/4)) * X + C 4 * C (1/4) := by ring
    rw [this, e1, e2]
    simp
    have f1 : C (13/4:ℝ) + 1 = C (17/4) := by rw [← C_1, ← C_add]; norm_num
    have f2 : C (13/4:ℝ) - C (3/2) * C (3/2) = 1 := by rw [← C_mul, ← C_sub, ← C_1]; norm_num
    rw [f1, f2]
  have c2 : (!![61/36, 25/54; 3/2, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C (9/4)) * (X - C (4/9)) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
    have e1 : (C (9/4 : ℝ) + C (4/9) : ℝ[X]) = C (97/36) := by rw [← C_add]; norm_num
    have e2 : (C (9/4 : ℝ) * C (4/9) : ℝ[X]) = C 1 := by rw [← C_mul]; norm_num
    have : (X - C (9/4:ℝ)) * (X - C (4/9)) = X ^ 2 - (C (9/4) + C (4/9)) * X + C (9/4) * C (4/9) := by ring
    rw [this, e1, e2]
    simp
    have f1 : C (61/36:ℝ) + 1 = C (97/36) := by rw [← C_1, ← C_add]; norm_num
    have f2 : C (61/36:ℝ) - C (25/54) * C (3/2) = 1 := by rw [← C_mul, ← C_sub, ← C_1]; norm_num
    rw [f1, f2]
  simp only [distance] at key
  rw [P1, P2, sumlog _ 4 (1/4) c1, sumlog _ (9/4) (4/9) c2] at key
  have l1 : Real.log (1/4 : ℝ) = - Real.log 4 := by
    rw [one_div, Real.log_inv]
  have l2 : Real.log (4/9 : ℝ) = - Real.log (9/4) := by
    rw [show (4/9 : ℝ) = (9/4)⁻¹ by norm_num, Real.log_inv]
  rw [l1, l2] at key
  have hpos : 0 < Real.log (9/4 : ℝ) := Real.log_pos (by norm_num)
  have hlt : Real.log (9/4 : ℝ) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have key2 := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp key
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at key2
  nlinarith
