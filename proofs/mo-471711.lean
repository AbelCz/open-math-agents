import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx1 hy1 hx2 hy2 hA hB
  have gen : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ : K), b₁ * a₁ = 1 → b₂ * a₂ = 1 → a₂ - a₁ ≠ 0 →
      b₂ - b₁ ≠ 0 →
      a₁ * (-((a₂ - a₁)⁻¹ * (c₂ - c₁))) + (-((b₂ - b₁)⁻¹ * (b₂ * c₂ - b₁ * c₁))) + c₁ = 0 ∧
      a₂ * (-((a₂ - a₁)⁻¹ * (c₂ - c₁))) + (-((b₂ - b₁)⁻¹ * (b₂ * c₂ - b₁ * c₁))) + c₂ = 0 := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ h1 h2 hA hB
    have hA' : a₁ - a₂ ≠ 0 := fun h => hA (by rw [← neg_sub, h, neg_zero])
    set D := (a₁ - a₂)⁻¹ with hD
    have hDm : (a₁ - a₂) * D = 1 := mul_inv_cancel₀ hA'
    have hinv : (a₂ - a₁)⁻¹ = -D := by rw [← neg_sub a₁ a₂, inv_neg]
    have hE2 : (b₂ - b₁)⁻¹ * b₂ = a₁ * D := by
      rw [inv_mul_eq_iff_eq_mul₀ hB]
      calc b₂ = b₂ * ((a₁ - a₂) * D) := by rw [hDm, mul_one]
        _ = (b₂ * a₁ - b₂ * a₂) * D := by noncomm_ring
        _ = (b₂ * a₁ - b₁ * a₁) * D := by rw [h1, h2]
        _ = (b₂ - b₁) * (a₁ * D) := by noncomm_ring
    have hE1 : (b₂ - b₁)⁻¹ * b₁ = a₂ * D := by
      rw [inv_mul_eq_iff_eq_mul₀ hB]
      calc b₁ = b₁ * ((a₁ - a₂) * D) := by rw [hDm, mul_one]
        _ = (b₁ * a₁ - b₁ * a₂) * D := by noncomm_ring
        _ = (b₂ * a₂ - b₁ * a₂) * D := by rw [h1, h2]
        _ = (b₂ - b₁) * (a₂ * D) := by noncomm_ring
    have hv : (b₂ - b₁)⁻¹ * (b₂ * c₂ - b₁ * c₁) = a₁ * D * c₂ - a₂ * D * c₁ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hE2, hE1]
    rw [hinv, hv]
    constructor
    · calc a₁ * -(-D * (c₂ - c₁)) + -(a₁ * D * c₂ - a₂ * D * c₁) + c₁
          = -((a₁ - a₂) * D * c₁) + c₁ := by noncomm_ring
        _ = 0 := by rw [hDm]; simp
    · calc a₂ * -(-D * (c₂ - c₁)) + -(a₁ * D * c₂ - a₂ * D * c₁) + c₂
          = -((a₁ - a₂) * D * c₂) + c₂ := by noncomm_ring
        _ = 0 := by rw [hDm]; simp
  have e1 : x₁⁻¹ * z₁ = (x₁⁻¹ * y₁) * (y₁⁻¹ * z₁) := by
    rw [mul_assoc, mul_inv_cancel_left₀ hy1]
  have e2 : x₂⁻¹ * z₂ = (x₂⁻¹ * y₂) * (y₂⁻¹ * z₂) := by
    rw [mul_assoc, mul_inv_cancel_left₀ hy2]
  have i1 : (x₁⁻¹ * y₁) * (y₁⁻¹ * x₁) = 1 := by
    rw [mul_assoc, mul_inv_cancel_left₀ hy1, inv_mul_cancel₀ hx1]
  have i2 : (x₂⁻¹ * y₂) * (y₂⁻¹ * x₂) = 1 := by
    rw [mul_assoc, mul_inv_cancel_left₀ hy2, inv_mul_cancel₀ hx2]
  obtain ⟨g1, g2⟩ := gen (y₁⁻¹ * x₁) (y₂⁻¹ * x₂) (x₁⁻¹ * y₁) (x₂⁻¹ * y₂) (y₁⁻¹ * z₁) (y₂⁻¹ * z₂)
    i1 i2 hA hB
  rw [← e1, ← e2] at g1 g2
  intro u v w
  constructor
  · have := congrArg (fun t => y₁ * t) g1
    simp only [mul_add, mul_zero, ← mul_assoc, mul_inv_cancel₀ hy1, one_mul] at this
    simpa [u, v, w, mul_assoc] using this
  · have := congrArg (fun t => y₂ * t) g2
    simp only [mul_add, mul_zero, ← mul_assoc, mul_inv_cancel₀ hy2, one_mul] at this
    simpa [u, v, w, mul_assoc] using this
