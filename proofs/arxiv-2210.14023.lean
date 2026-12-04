import OMAStatements.S_arxiv_2210_14023
import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.S_arxiv_2210_14023

private lemma sqrt_facts {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A ∧ star (CFC.sqrt A) = CFC.sqrt A ∧
      IsUnit (CFC.sqrt A).det := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ A := hA.posSemidef.nonneg
  have h1 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A h0
  refine ⟨h1, ?_, ?_⟩
  · exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  · have hd : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
      rw [← Matrix.det_mul, h1]
    have : A.det ≠ 0 := hA.det_pos.ne'
    rw [isUnit_iff_ne_zero]
    intro h
    rw [h] at hd
    simp at hd
    exact this hd.symm

end OMA.S_arxiv_2210_14023

open OMA.S_arxiv_2210_14023 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  obtain ⟨hPP, hPs, hPu⟩ := sqrt_facts A hA
  obtain ⟨hQQ, hQs, hQu⟩ := sqrt_facts B hB
  show ∃ U ∈ unitary (Matrix ι ι ℂ),
      CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A
        = CFC.sqrt A * U * CFC.sqrt B
  set P := CFC.sqrt A with hP
  set Q := CFC.sqrt B with hQ
  have hPi : star (P⁻¹) = P⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hPs]
  have hQi : star (Q⁻¹) = Q⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hQs]
  have hC : (0 : Matrix ι ι ℂ) ≤ P⁻¹ * B * P⁻¹ := by
    have := hB.posSemidef.conjTranspose_mul_mul_same (P⁻¹)
    rw [← Matrix.star_eq_conjTranspose, hPi] at this
    exact this.nonneg
  set S := CFC.sqrt (P⁻¹ * B * P⁻¹) with hS
  have hSS : S * S = P⁻¹ * B * P⁻¹ := CFC.sqrt_mul_sqrt_self _ hC
  have hSs : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hP1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have hP2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  have hQ1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQu
  have hQ2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQu
  refine ⟨S * P * Q⁻¹, ?_, ?_⟩
  · have h1 : star (S * P * Q⁻¹) * (S * P * Q⁻¹) = 1 := by
      rw [star_mul, star_mul, hQi, hPs, hSs]
      calc Q⁻¹ * (P * S) * (S * P * Q⁻¹) = Q⁻¹ * P * (S * S) * P * Q⁻¹ := by
            simp only [mul_assoc]
        _ = Q⁻¹ * (P * P⁻¹) * B * (P⁻¹ * P) * Q⁻¹ := by rw [hSS]; simp only [mul_assoc]
        _ = Q⁻¹ * (Q * Q) * Q⁻¹ := by rw [hP1, hP2, hQQ]; simp
        _ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by simp only [mul_assoc]
        _ = 1 := by rw [hQ1, hQ2]; simp
    rw [Unitary.mem_iff]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  · calc P * S * P = P * S * P * (Q⁻¹ * Q) := by rw [hQ2]; simp
      _ = P * (S * P * Q⁻¹) * Q := by simp only [mul_assoc]
