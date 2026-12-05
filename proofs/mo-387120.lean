import OMAStatements.S_mo_387120
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_387120

theorem OMA.solution : type_of% @OMA.S_mo_387120.main := by
  intro E F _ _ _ _ _ _ D A C L M hM a b c K κ hK hκ h1 h2
  set N : ℝ := ‖M‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set Λ : ℝ := 1 / κ + |a| * N ^ 2 + |b| + |c| * N ^ 2 + 1 with hΛ
  have hΛpos : 0 < Λ := by
    have : 0 < 1 / κ := by positivity
    have : 0 ≤ |a| * N ^ 2 := by positivity
    have : 0 ≤ |c| * N ^ 2 := by positivity
    have := abs_nonneg b
    linarith
  have hmain : ∀ h ∈ D, modifiedInner A C M a b c h h ≤ Λ * energy A C M h := by
    intro h hh
    set P := ‖A h‖ with hP
    set Q := ‖M (M (C h))‖ with hQ
    have hP0 : 0 ≤ P := norm_nonneg _
    have hQ0 : 0 ≤ Q := norm_nonneg _
    have hen : energy A C M h = P ^ 2 + Q ^ 2 := rfl
    have hκh := h2 h hh
    rw [hen] at hκh
    have t1 : ⟪h, h⟫_ℝ ≤ (1 / κ) * (P ^ 2 + Q ^ 2) := by
      rw [real_inner_self_eq_norm_sq, div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ]
      linarith
    have hMA : ‖M (A h)‖ ≤ N * P := M.le_opNorm _
    have t2 : a * ⟪M (A h), M (A h)⟫_ℝ ≤ |a| * N ^ 2 * P ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      have : ‖M (A h)‖ ^ 2 ≤ (N * P) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) hMA
      calc a * ‖M (A h)‖ ^ 2 ≤ |a| * ‖M (A h)‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
        _ ≤ |a| * (N * P) ^ 2 := by apply mul_le_mul_of_nonneg_left this (abs_nonneg a)
        _ = |a| * N ^ 2 * P ^ 2 := by ring
    have hsym : ⟪M (M (A h)), C h⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := by
      have e1 : ⟪M (M (A h)), C h⟫_ℝ = ⟪M (A h), M (C h)⟫_ℝ := hM (M (A h)) (C h)
      have e2 : ⟪M (A h), M (C h)⟫_ℝ = ⟪A h, M (M (C h))⟫_ℝ := hM (A h) (M (C h))
      rw [e1, e2]
    have hu : |⟪M (M (A h)), C h⟫_ℝ| ≤ P * Q := by
      rw [hsym]
      exact (abs_real_inner_le_norm _ _)
    have t3 : -(b * (⟪M (M (A h)), C h⟫_ℝ + ⟪M (M (A h)), C h⟫_ℝ)) ≤ |b| * (P ^ 2 + Q ^ 2) := by
      have e : -(b * (⟪M (M (A h)), C h⟫_ℝ + ⟪M (M (A h)), C h⟫_ℝ)) = -(2 * b * ⟪M (M (A h)), C h⟫_ℝ) := by ring
      rw [e]
      have : -(2 * b * ⟪M (M (A h)), C h⟫_ℝ) ≤ |2 * b * ⟪M (M (A h)), C h⟫_ℝ| := neg_le_abs _
      refine this.trans ?_
      rw [abs_mul, abs_mul, abs_two]
      have h3 : 2 * |b| * |⟪M (M (A h)), C h⟫_ℝ| ≤ 2 * |b| * (P * Q) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      have h4 : 2 * (P * Q) ≤ P ^ 2 + Q ^ 2 := by nlinarith [sq_nonneg (P - Q)]
      calc 2 * |b| * |⟪M (M (A h)), C h⟫_ℝ| ≤ 2 * |b| * (P * Q) := h3
        _ = |b| * (2 * (P * Q)) := by ring
        _ ≤ |b| * (P ^ 2 + Q ^ 2) := mul_le_mul_of_nonneg_left h4 (abs_nonneg b)
    have hM3 : ‖M (M (M (C h)))‖ ≤ N * Q := M.le_opNorm _
    have t4 : c * ⟪M (M (M (C h))), M (M (M (C h)))⟫_ℝ ≤ |c| * N ^ 2 * Q ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      have : ‖M (M (M (C h)))‖ ^ 2 ≤ (N * Q) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) hM3
      calc c * ‖M (M (M (C h)))‖ ^ 2 ≤ |c| * ‖M (M (M (C h)))‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
        _ ≤ |c| * (N * Q) ^ 2 := by apply mul_le_mul_of_nonneg_left this (abs_nonneg c)
        _ = |c| * N ^ 2 * Q ^ 2 := by ring
    unfold modifiedInner
    have hP2 : 0 ≤ P ^ 2 := by positivity
    have hQ2 : 0 ≤ Q ^ 2 := by positivity
    have ha : 0 ≤ |a| * N ^ 2 := by positivity
    have hb : 0 ≤ |b| := abs_nonneg b
    have hc : 0 ≤ |c| * N ^ 2 := by positivity
    rw [hΛ]
    nlinarith [mul_nonneg ha hQ2, mul_nonneg hc hP2, t1, t2, t3, t4, hP2, hQ2]
  refine ⟨K / Λ, by positivity, fun h hh => ?_⟩
  calc K / Λ * modifiedInner A C M a b c h h ≤ K / Λ * (Λ * energy A C M h) :=
        mul_le_mul_of_nonneg_left (hmain h hh) (by positivity)
    _ = K * energy A C M h := by field_simp
    _ ≤ _ := h1 h hh
