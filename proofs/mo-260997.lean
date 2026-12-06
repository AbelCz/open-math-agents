import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  classical
  let M : G → Matrix ((I × J) × K) ((I × J) × K) ℂ := fun g => (ρ g ⊗ₖ τ g) ⊗ₖ υ g
  have hM : ∀ a b, M (a * b) = M a * M b := by
    intro a b
    simp only [M, map_mul, Matrix.mul_kronecker_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let P : Matrix ((I × J) × K) ((I × J) × K) ℂ := (Fintype.card G : ℂ)⁻¹ • ∑ g, M g
  have hMP : ∀ a, M a * P = P := by
    intro a
    simp only [P, Matrix.mul_smul, Finset.mul_sum, ← hM]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun g => rfl)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [Matrix.mulVec_mulVec, hMP]
    · intro hv
      refine ⟨v, ?_⟩
      simp only [P, Matrix.smul_mulVec, Matrix.sum_mulVec]
      rw [Finset.sum_congr rfl (fun g _ => hv g), Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · calc P * P = (Fintype.card G : ℂ)⁻¹ • ∑ g, M g * P := by
          simp only [P, Matrix.smul_mul, Matrix.sum_mul]
      _ = P := by
          simp only [hMP, Finset.sum_const, Finset.card_univ]
          rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro h k
    simp only [P, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    show _ = (((ρ g ⊗ₖ τ g) ⊗ₖ υ g) * ((1 ⊗ₖ τ h) ⊗ₖ υ k)).trace
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      Matrix.trace_kronecker, mul_one, ← map_mul, ← map_mul]
