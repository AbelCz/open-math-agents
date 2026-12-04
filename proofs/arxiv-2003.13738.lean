import OMAStatements.S_arxiv_2003_13738
import Mathlib

open Matrix

open OMA.S_arxiv_2003_13738 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13738.main := by
  intro K ι _ _ _ M p c hp hc hM hE
  show eulerValue M c / eulerValue (M⁻¹)ᵀ (p⁻¹ / c) =
    ((1 - (p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹ * (1 - p⁻¹ • ((p⁻¹ / c) • (M⁻¹)ᵀ)⁻¹)).det
  set φ := (p⁻¹ / c) • (M⁻¹)ᵀ with hφ
  have hφinv : φ⁻¹ = (p * c) • Mᵀ := by
    apply Matrix.inv_eq_right_inv
    show ((p⁻¹ / c) • (M⁻¹)ᵀ) * ((p * c) • Mᵀ) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.transpose_one]
    have : p⁻¹ / c * (p * c) = 1 := by field_simp
    rw [this, one_smul]
  have h1 : (1 : Matrix ι ι K) - p⁻¹ • φ⁻¹ = (1 - c • M)ᵀ := by
    rw [hφinv, smul_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    have : p⁻¹ * (p * c) = c := by field_simp
    rw [this]
  rw [Matrix.det_mul, h1, Matrix.det_transpose, Matrix.det_nonsing_inv]
  unfold eulerValue
  rw [div_eq_mul_inv, mul_comm]
  rw [Ring.inverse_eq_inv', hφ]
