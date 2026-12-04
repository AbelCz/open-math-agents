import OMAStatements.S_arxiv_2605_30886
import Mathlib

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886.main := by
  intro n Q v eig c hQ hv hQv hA hc
  have hkey : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → (Q * S).trace ≤ eig * S.trace := by
    intro S hS
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
    have h1 := (hA.mul_mul_conjTranspose_same B).trace_nonneg
    have h2 : (B * (eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Q) * Bᴴ).trace =
        eig * (star B * B).trace - (Q * (star B * B)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, star_eq_conjTranspose, Matrix.mul_assoc,
        Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul,
        smul_eq_mul]
    rw [h2] at h1
    linarith
  have hvv : (vecMulVec v v).PosSemidef := by
    have := posSemidef_vecMulVec_self_star v
    rwa [show star v = v from by ext i; simp] at this
  have htr : (vecMulVec v v).trace = 1 := by rw [trace_vecMulVec, hv]
  have hQtr : (Q * vecMulVec v v).trace = eig := by
    rw [Matrix.mul_vecMulVec, trace_vecMulVec, hQv, smul_dotProduct, hv, smul_eq_mul, mul_one]
  intro candidate
  by_cases he : 0 < eig
  · have hcand : candidate = c • vecMulVec v v := if_pos he
    rw [hcand]
    refine ⟨hvv.smul hc, ?_, ?_, ?_⟩
    · rw [trace_smul, htr]; simp
    · intro S hS hSc
      rw [Matrix.mul_smul, trace_smul, hQtr, smul_eq_mul]
      have := hkey S hS
      nlinarith
    · intro _; rw [trace_smul, htr]; simp
  · have hcand : candidate = 0 := if_neg he
    rw [hcand]
    refine ⟨PosSemidef.zero, ?_, ?_, ?_⟩
    · simpa using hc
    · intro S hS hSc
      have := hkey S hS
      have h3 := hS.trace_nonneg
      simp only [Matrix.mul_zero, trace_zero]
      nlinarith
    · intro h; exact absurd h he
