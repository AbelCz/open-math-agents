import OMAStatements.S_arxiv_2301_13351
import Mathlib

open Matrix in
open scoped MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG hΔ hκ S c A B
  have hMnn : 0 ≤ M := hM.posSemidef.nonneg
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hMnn
  have hSpsd : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hSt : Sᵀ = S := by
    have := hSpsd.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hdet : IsUnit S.det := by
    have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
    rw [← hSS, Matrix.det_mul] at hd
    exact isUnit_of_mul_isUnit_left hd
  have hSu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).2 hdet
  have hMS : M * S⁻¹ = S := by
    rw [← hSS, Matrix.mul_assoc, Matrix.mul_nonsing_inv S hdet, Matrix.mul_one]
  have hc : 0 ≤ c := inv_nonneg.2 (mul_pos hΔ hκ).le
  refine ⟨hSu, ?_, ?_⟩
  · show S * (1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)) * S⁻¹ = 1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_nonsing_inv S hdet,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    calc S * ((G⁻¹)ᵀ * M * G⁻¹ * M) * S⁻¹ = S * (G⁻¹)ᵀ * M * G⁻¹ * (M * S⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = S * (G⁻¹)ᵀ * M * G⁻¹ * S := by rw [hMS]
  · show (1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)).PosDef
    have hN : S * (G⁻¹)ᵀ * M * G⁻¹ * S = (G⁻¹ * S)ᴴ * M * (G⁻¹ * S) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hSt]
      simp only [Matrix.mul_assoc]
    rw [hN]
    exact Matrix.PosDef.one.add_posSemidef
      ((hM.posSemidef.conjTranspose_mul_mul_same (G⁻¹ * S)).smul hc)
