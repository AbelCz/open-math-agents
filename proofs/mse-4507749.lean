import OMAStatements.S_mse_4507749

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hexp : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ))
      (Real.exp x - 1 - x) := by
    intro x
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    rw [← Real.exp_eq_exp_ℝ] at h
    have h2 := (hasSum_nat_add_iff' 2).mpr h
    simpa [Finset.sum_range_succ, sub_sub] using h2
  have hsum : ∀ n : ℕ, Summable (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ (n + 2)) := by
    intro n
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < n + 2 by omega))
    refine this.congr fun k => ?_
    push_cast
    rw [one_div_pow]
  have hA : ∀ n : ℕ, ENNReal.ofReal (OMA.S_mse_4507749.zeta (n + 2) / ((n + 2).factorial : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
    intro n
    unfold OMA.S_mse_4507749.zeta
    simp_rw [← one_div_pow]
    rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((hsum n).div_const _)]
  simp_rw [hA]
  rw [ENNReal.tsum_comm]
  congr 1; ext k
  have hx0 := hexp (1 / ((k : ℝ) + 1))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hx0.summable, hx0.tsum_eq]
