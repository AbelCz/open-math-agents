import OMAStatements.S_arxiv_1907_11633

-- Problem: Vector-valued $q$-variational inequalities for averaging operators and Hilbert transform
-- Upstream: formal-conjectures statements/arxiv-1907.11633.lean:0 (declaration OMA.S_arxiv_1907_11633.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_11633.main := by
  intro ε x hε hx
  congr 1
  have hc : 0 < |x| / ε := div_pos (abs_pos.mpr hx) hε
  have hc2 : (|x| / ε) ^ 2 = x ^ 2 / ε ^ 2 := by rw [div_pow, sq_abs]
  have hset : {y : ℝ | |x| > ε * y} = Iio (|x| / ε) := by
    ext y
    simp only [mem_setOf_eq, mem_Iio, gt_iff_lt]
    rw [lt_div_iff₀ hε, mul_comm]
  rw [hset, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc.le]
  have hcont : Continuous (fun y : ℝ => 1 / x * (2 * y / (1 + y ^ 2) ^ 2)) :=
    Continuous.mul continuous_const
      (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity))
  have hderiv : ∀ y ∈ uIcc 0 (|x| / ε),
      HasDerivAt (fun y : ℝ => 1 / x * (-(1 + y ^ 2)⁻¹)) (1 / x * (2 * y / (1 + y ^ 2) ^ 2)) y := by
    intro y _
    have hne : (1 + y ^ 2) ≠ 0 := by positivity
    have h := (((((hasDerivAt_id' y).pow 2).const_add 1).inv hne).neg).const_mul (1 / x)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [hc2]
  field_simp
  ring
