import OMAStatements.S_mo_373689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  have hc : Continuous f := hf1.continuous
  have hdc : Continuous (deriv f) := hf1.continuous_deriv le_rfl
  have hdper : Function.Periodic (deriv f) ℓ := by
    intro t
    have h := deriv_comp_add_const (f := f) (a := ℓ) (x := t)
    have e : (fun s => f (s + ℓ)) = f := funext hper
    rw [e] at h
    exact h.symm
  set g : ℝ → ℝ := fun t => f t ^ 2 + deriv f t ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  have hgper : Function.Periodic g ℓ := by
    intro t; simp [hg, hper t, hdper t]
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  -- minimum point
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_isMinOn
    (Set.nonempty_Icc.2 hℓ.le) (hc.pow 2).continuousOn
  have hA : ℓ * f x0 ^ 2 ≤ ∫ t in (0:ℝ)..ℓ, f t ^ 2 := by
    have := intervalIntegral.integral_mono_on hℓ.le (continuous_const.intervalIntegrable 0 ℓ : IntervalIntegrable (fun _ : ℝ => f x0 ^ 2) MeasureTheory.volume 0 ℓ)
      ((hc.pow 2).intervalIntegrable 0 ℓ) (fun t ht => hmin ht)
    simpa [mul_comm] using this
  -- shift
  set m : ℤ := ⌊(x - x0) / ℓ⌋ with hm
  set a : ℝ := x0 + m * ℓ with ha
  have hfa : f a = f x0 := (hper.int_mul m) x0
  have h1 : (m : ℝ) ≤ (x - x0) / ℓ := Int.floor_le _
  have h2 : (x - x0) / ℓ < m + 1 := Int.lt_floor_add_one _
  have hax : a ≤ x := by
    rw [le_div_iff₀ hℓ] at h1; rw [ha]; linarith
  have hxa : x ≤ a + ℓ := by
    rw [div_lt_iff₀ hℓ] at h2; rw [ha]; linarith
  -- FTC
  have hder : ∀ t, HasDerivAt (fun s => f s ^ 2) (2 * f t * deriv f t) t := by
    intro t
    have hd : HasDerivAt f (deriv f t) t := (hf1.differentiable (by simp) t).hasDerivAt
    have h := hd.mul hd
    exact (h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun s => by simp [sq]))
  have hftc : f x ^ 2 - f a ^ 2 = ∫ t in a..x, 2 * f t * deriv f t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  have hle1 : ∫ t in a..x, 2 * f t * deriv f t ≤ ∫ t in a..x, g t := by
    apply intervalIntegral.integral_mono_on hax
      (by apply Continuous.intervalIntegrable; fun_prop)
      (hgc.intervalIntegrable _ _)
    intro t _
    simp only [hg]
    nlinarith [sq_nonneg (f t - deriv f t)]
  have hle2 : ∫ t in a..x, g t ≤ ∫ t in (0:ℝ)..ℓ, g t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := MeasureTheory.volume) a x)
      (hgc.intervalIntegrable (μ := MeasureTheory.volume) x (a + ℓ))
    have hnn : 0 ≤ ∫ t in x..(a + ℓ), g t :=
      intervalIntegral.integral_nonneg hxa (fun t _ => hg0 t)
    have hp := hgper.intervalIntegral_add_eq a 0
    rw [zero_add] at hp
    linarith
  have hN : ∫ t in (0:ℝ)..ℓ, g t =
      (∫ t in (0:ℝ)..ℓ, f t ^ 2) + ∫ t in (0:ℝ)..ℓ, deriv f t ^ 2 := by
    simp only [hg]
    exact intervalIntegral.integral_add ((hc.pow 2).intervalIntegrable 0 ℓ)
      ((hdc.pow 2).intervalIntegrable 0 ℓ)
  have hI1 : 0 ≤ ∫ t in (0:ℝ)..ℓ, f t ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le (fun t _ => by positivity)
  have hI2 : 0 ≤ ∫ t in (0:ℝ)..ℓ, deriv f t ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le (fun t _ => by positivity)
  set P := ∫ t in (0:ℝ)..ℓ, f t ^ 2
  set Q := ∫ t in (0:ℝ)..ℓ, deriv f t ^ 2
  have hfx : f x ^ 2 ≤ f x0 ^ 2 + (P + Q) := by
    rw [hfa] at hftc
    linarith
  have hfx0 : f x0 ^ 2 ≤ P / ℓ := by
    rw [le_div_iff₀ hℓ]; linarith
  have hfinal : f x ^ 2 ≤ (1 + 1 / ℓ) * (P + Q) := by
    have : P / ℓ ≤ (1 / ℓ) * (P + Q) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hconst : 1 + 1 / ℓ ≤ ℓ / 2 + 2 / ℓ := by
    have : 1 ≤ ℓ / 2 + 1 / ℓ := by
      have h3 : 0 ≤ (ℓ - 1) ^ 2 := sq_nonneg _
      have : ℓ / 2 + 1 / ℓ - 1 = (ℓ ^ 2 - 2 * ℓ + 2) / (2 * ℓ) := by field_simp; ring
      have h4 : 0 ≤ (ℓ ^ 2 - 2 * ℓ + 2) / (2 * ℓ) := by
        apply div_nonneg <;> nlinarith
      linarith
    have : 2 / ℓ = 1 / ℓ + 1 / ℓ := by ring
    linarith
  calc f x ^ 2 ≤ (1 + 1 / ℓ) * (P + Q) := hfinal
    _ ≤ (ℓ / 2 + 2 / ℓ) * (P + Q) := mul_le_mul_of_nonneg_right hconst (by linarith)
    _ = (ℓ / 2 + 2 / ℓ) * ∫ t in (0 : ℝ)..ℓ, (f t ^ 2 + deriv f t ^ 2) := by rw [← hN]
