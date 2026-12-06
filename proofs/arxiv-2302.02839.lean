import OMAStatements.S_arxiv_2302_02839

-- Problem: On the convergence of adaptive Galerkin FEM for parametric PDEs with lognormal coefficients
-- Upstream: formal-conjectures statements/arxiv-2302.02839.lean:0 (declaration OMA.S_arxiv_2302_02839.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2302_02839 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α h1 h0 hD y
  have hσ : 0 < σ := by linarith
  set s := Real.sqrt (α + (1 - α) * σ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hD
  have hss : s ^ 2 = α + (1 - α) * σ ^ 2 := Real.sq_sqrt hD.le
  have ha0 : 0 < σ / s := div_pos hσ hs0
  have hadj : adjustedSD σ α = σ / s := rfl
  rw [hadj]
  have hnn : (Real.toNNReal ((σ / s) ^ 2) : ℝ) = (σ / s) ^ 2 := Real.coe_toNNReal _ (by positivity)
  simp only [ProbabilityTheory.gaussianPDFReal, hnn, sub_zero]
  have e1 : (densityRatio σ y) ^ α = (1 / σ) ^ α * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) := by
    unfold densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  have e2 : σ ^ α * (1 / σ) ^ α = 1 := by
    rw [← Real.mul_rpow hσ.le (by positivity)]
    rw [one_div, mul_inv_cancel₀ hσ.ne', Real.one_rpow]
  have e3 : Real.sqrt (2 * Real.pi * (σ / s) ^ 2) = Real.sqrt (2 * Real.pi) * (σ / s) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha0.le]
  have hexp : (1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α + -y ^ 2 / (2 * 1) = -y ^ 2 / (2 * (σ / s) ^ 2) := by
    rw [div_pow]
    field_simp
    nlinarith [hss]
  have hL : (σ ^ α / (σ / s)) * (densityRatio σ y) ^ α *
      ((Real.sqrt (2 * Real.pi * (((1 : NNReal) : ℝ)))) ⁻¹ * Real.exp (-y ^ 2 / (2 * ((1 : NNReal) : ℝ)))) =
      (1 / (σ / s)) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α + -y ^ 2 / (2 * 1)) := by
    rw [e1, Real.exp_add]
    have : (σ ^ α / (σ / s)) * ((1 / σ) ^ α * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α)) *
      ((Real.sqrt (2 * Real.pi * (((1 : NNReal) : ℝ)))) ⁻¹ * Real.exp (-y ^ 2 / (2 * ((1 : NNReal) : ℝ)))) =
      (σ ^ α * (1 / σ) ^ α) * (1 / (σ / s)) * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2 * α) * Real.exp (-y ^ 2 / (2 * 1))) := by
      simp only [NNReal.coe_one, mul_one]
      ring
    rw [this, e2, one_mul]
  rw [hL, hexp, e3]
  field_simp


