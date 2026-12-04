import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  classical
  obtain ⟨T, hT⟩ : ∃ T : G → Matrix ((I × J) × K) ((I × J) × K) ℂ,
      ∀ g, T g = (ρ g ⊗ₖ τ g) ⊗ₖ υ g := ⟨_, fun g => rfl⟩
  have hTmul : ∀ g h, T (g * h) = T g * T h := by
    intro g h
    simp only [hT, map_mul, Matrix.mul_kronecker_mul]
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsumc : (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ) = 1 := inv_mul_cancel₀ hc
  obtain ⟨P, hP⟩ : ∃ P : Matrix ((I × J) × K) ((I × J) × K) ℂ,
      P = (Fintype.card G : ℂ)⁻¹ • ∑ g, T g := ⟨_, rfl⟩
  have hTP : ∀ s, T s * P = P := by
    intro s
    rw [hP, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    simp only [← hTmul]
    exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun g => rfl)
  have hconst : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (x : M),
      (Fintype.card G : ℂ)⁻¹ • ∑ _g : G, x = x := by
    intro M _ _ x
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hsumc, one_smul]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [← hT, Matrix.mulVec_mulVec, hTP]
    · intro hv
      have hv' : ∀ g, T g *ᵥ v = v := fun g => by rw [hT]; exact hv g
      refine ⟨v, ?_⟩
      rw [hP, Matrix.smul_mulVec, Matrix.sum_mulVec]
      simp only [hv']
      exact hconst _ v
  · have h1 : P * P = (Fintype.card G : ℂ)⁻¹ • ∑ s, T s * P := by
      nth_rewrite 1 [hP]
      rw [Matrix.smul_mul, Finset.sum_mul]
    rw [h1]
    simp only [hTP]
    exact hconst _ P
  · intro h k
    rw [hP, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    simp only [hT, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, map_mul]
