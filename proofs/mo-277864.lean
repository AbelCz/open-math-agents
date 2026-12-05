import OMAStatements.S_mo_277864
import Mathlib

-- Problem: An Optimization Problem for Exponential Polynomials
-- Upstream: formal-conjectures statements/mo-277864.lean:0 (declaration OMA.S_mo_277864.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  set θ : ℝ := 2 * Real.pi * k / n with hθ
  have hw : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) =
      Complex.exp (Complex.I * ((j * θ : ℝ) : ℂ)) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [hθ]
    push_cast
    field_simp
  have hs1 : Real.sin (Real.pi * k / n) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hn]
      have : (k:ℝ) < n := by exact_mod_cast hkn
      nlinarith [Real.pi_pos]
  have hn1 : ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * k / n)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have : θ / 2 = Real.pi * k / n := by simp only [hθ]; ring
    rw [this]; simp [abs_mul]
  have hne : Complex.exp (Complex.I * ((θ : ℝ) : ℂ)) ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hn1
    have := abs_pos.mpr hs1
    linarith
  simp_rw [hw]
  have hpow : ∀ j : ℕ, Complex.exp (Complex.I * ((j * θ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((θ : ℝ) : ℂ))) ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  rw [geom_sum_eq hne, norm_div, hpow ℓ |>.symm]
  have hn2 : ‖Complex.exp (Complex.I * ((ℓ * θ : ℝ) : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * ℓ * k / n)| := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have : (ℓ * θ) / 2 = Real.pi * ℓ * k / n := by simp only [hθ]; ring
    rw [this]; simp [abs_mul]
  rw [hn2, hn1, mul_div_mul_left _ _ (two_ne_zero), div_pow, div_pow, sq_abs, sq_abs]

