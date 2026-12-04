import OMAStatements.S_arxiv_2403_03158

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α h0 h2
  have key : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt
      (fun r : ℝ => ((α * r ^ (α - 1)) ^ 2 + (r ^ α - 1) * (α * (α - 1) * r ^ (α - 2))) * (2 - r) ^ 2
        + 2 * ((r ^ α - 1) * (α * r ^ (α - 1))) * (2 - r) + (r ^ α - 1) ^ 2)
      ((3 * (α * x ^ (α - 1)) * (α * (α - 1) * x ^ (α - 2)) -
        (1 - x ^ α) * (α * (α - 1) * (α - 2) * x ^ (α - 3))) * (2 - x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have ha : HasDerivAt (fun r : ℝ => r ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    have hb : HasDerivAt (fun r : ℝ => r ^ (α - 1)) ((α - 1) * x ^ (α - 2)) x := by
      have := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx0)
      rwa [show α - 1 - 1 = α - 2 by ring] at this
    have hc : HasDerivAt (fun r : ℝ => r ^ (α - 2)) ((α - 2) * x ^ (α - 3)) x := by
      have := Real.hasDerivAt_rpow_const (p := α - 2) (Or.inl hx0)
      rwa [show α - 2 - 1 = α - 3 by ring] at this
    have hl : HasDerivAt (fun r : ℝ => 2 - r) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 2
    have h1 := ((((hb.const_mul α).pow 2).add ((ha.sub_const 1).mul (hc.const_mul (α * (α - 1))))).mul
      (hl.pow 2)).add ((((ha.sub_const 1).mul (hb.const_mul α)).const_mul 2).mul hl)
    have h3 := h1.add ((ha.sub_const 1).pow 2)
    exact h3.congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
  have hint : IntervalIntegrable (fun x : ℝ => (3 * (α * x ^ (α - 1)) * (α * (α - 1) * x ^ (α - 2)) -
        (1 - x ^ α) * (α * (α - 1) * (α - 2) * x ^ (α - 3))) * (2 - x) ^ 2) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    have hc : ∀ p : ℝ, ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc 1 2) := by
      intro p x hx
      exact (Real.continuousAt_rpow_const x p (Or.inl (by linarith [hx.1]))).continuousWithinAt
    have c1 := hc (α - 1)
    have c2 := hc (α - 2)
    have c3 := hc (α - 3)
    have c0 := hc α
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key hint]
  have h21 : (1 : ℝ) < 2 ^ α := Real.one_lt_rpow (by norm_num) h0
  simp only [Real.one_rpow, sub_self, zero_mul, mul_zero, add_zero]
  nlinarith [sq_pos_of_pos (sub_pos.mpr h21)]
