import OMAStatements.S_mo_148548

open OMA.S_mo_148548
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a hd hs ha0 hrad
  have hrad' : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt (fun r hr => ?_)
    have hr1 : (r : ℝ≥0∞) < 1 := hr
    have hr1' : r < 1 := by exact_mod_cast hr1
    set r' : ℝ≥0 := NNReal.sqrt r with hr'
    have hr'r : r' * r' = r := NNReal.mul_self_sqrt r
    have hr'1 : r' < 1 := by
      by_contra hcon
      push_neg at hcon
      have : 1 ≤ r' * r' := by nlinarith [(NNReal.coe_le_coe.2 hcon : (1:ℝ) ≤ r')]
      exact absurd (hr'r ▸ this) (not_le.2 hr1')
    have hlt : (r' : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      lt_of_lt_of_le (by exact_mod_cast hr'1) hrad
    obtain ⟨C, hCpos, hC⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius hlt
    refine FormalMultilinearSeries.le_radius_of_bound _ (scale ^ d * C * C) (fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm]
    unfold lagged
    by_cases hn : d < n
    · rw [if_pos hn]
      have hnorm : ‖(scale : ℂ) ^ d * a n * star (a (n - d))‖
          = scale ^ d * ‖a n‖ * ‖a (n - d)‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
          norm_star]
      rw [hnorm]
      have h1 := hC n
      have h2 := hC (n - d)
      rw [FormalMultilinearSeries.ofScalars_norm] at h1 h2
      have hr'0 : (0:ℝ) ≤ r' := r'.2
      have hr'1' : (r' : ℝ) ≤ 1 := by exact_mod_cast hr'1.le
      have hpow : (r' : ℝ) ^ n ≤ (r' : ℝ) ^ (n - d) :=
        pow_le_pow_of_le_one hr'0 hr'1' (by omega)
      have hrn : (r : ℝ) ^ n = (r' : ℝ) ^ n * (r' : ℝ) ^ n := by
        rw [← mul_pow, ← NNReal.coe_mul, hr'r]
      rw [hrn]
      have ha1 : 0 ≤ ‖a n‖ := norm_nonneg _
      have ha2 : 0 ≤ ‖a (n - d)‖ := norm_nonneg _
      have hp1 : 0 ≤ (r' : ℝ) ^ n := pow_nonneg hr'0 _
      have hsd : 0 ≤ scale ^ d := pow_nonneg hs.le _
      calc scale ^ d * ‖a n‖ * ‖a (n - d)‖ * ((r' : ℝ) ^ n * (r' : ℝ) ^ n)
          ≤ scale ^ d * ‖a n‖ * ‖a (n - d)‖ * ((r' : ℝ) ^ n * (r' : ℝ) ^ (n - d)) := by
            gcongr
        _ = scale ^ d * (‖a n‖ * (r' : ℝ) ^ n) * (‖a (n - d)‖ * (r' : ℝ) ^ (n - d)) := by ring
        _ ≤ scale ^ d * C * C := by gcongr
    · rw [if_neg hn]
      simp only [norm_zero, zero_mul]
      positivity
  refine ⟨hrad', ?_⟩
  have hb := (FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le one_pos hrad')
  have hb1 := hb.mono one_pos hrad'
  intro x hx
  exact hb1.analyticAt_of_mem hx
