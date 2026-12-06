import OMAStatements.S_arxiv_2108_11612

-- Problem: On the equivalence of Sobolev norms in Malliavin spaces
-- Upstream: formal-conjectures statements/arxiv-2108.11612.lean:0 (declaration OMA.S_arxiv_2108_11612.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  have h1 : (∫ x, |x| ^ q ∂gaussianReal 0 1) =
      ∫ x, (Real.sqrt (2 * Real.pi))⁻¹ * (fun t : ℝ => t ^ q * Real.exp (-(1/2) * t ^ (2:ℝ))) |x| := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [gaussianPDFReal_def, smul_eq_mul]
    have : |x| ^ (2:ℝ) = x ^ 2 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [this]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have e : -x ^ 2 / 2 = -(1/2) * x ^ 2 := by ring
    rw [e]
    ring
  rw [h1, integral_const_mul, integral_comp_abs (f := fun t : ℝ => t ^ q * Real.exp (-(1/2) * t ^ (2:ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num)]
  have hs : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := Real.sqrt_mul (by norm_num) _
  have h2 : ((1:ℝ)/2) ^ (-(q + 1) / 2) = (2:ℝ) ^ ((q + 1) / 2) := by
    rw [show (1:ℝ)/2 = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  have h3 : (2:ℝ) ^ ((q + 1) / 2) = (2:ℝ) ^ (q / 2) * Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [h2, h3, hs]
  have : Real.sqrt 2 ≠ 0 := by positivity
  have : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp


