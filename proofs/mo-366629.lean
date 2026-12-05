import OMAStatements.S_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  have hF : ∀ s ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, x u) (x s) s :=
    fun s _ => intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable _ _)
      (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt
  have hv : ∀ s ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun s : ℝ => s - t) 1 s :=
    fun s _ => (hasDerivAt_id s).sub_const t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hv
    (hx.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one, intervalIntegral.integral_same, zero_mul, sub_self, mul_zero, zero_sub] at h
  rw [h, ← intervalIntegral.integral_neg]
  congr 1
  ext s
  ring
