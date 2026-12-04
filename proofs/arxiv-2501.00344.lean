import OMAStatements.S_arxiv_2501_00344

-- Problem: Superdiffusive Central Limit Theorem for the Stochastic Burgers Equation at the critical dimension
-- Upstream: formal-conjectures statements/arxiv-2501.00344.lean:0 (declaration OMA.S_arxiv_2501_00344.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2501_00344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ hτ
  have hν : 0 < nu τ := by
    unfold nu
    have : (0 : ℝ) < max 1 (Real.log τ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have hc : 0 < nu τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hν _
  constructor
  · unfold profile
    rw [mul_zero, zero_add, ← Real.rpow_mul hν.le]
    norm_num
  · intro x hx
    have hB : 0 < (3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ) := by positivity
    have hfun : profile τ = fun x : ℝ =>
        ((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - nu τ := by
      funext y; rfl
    have e1 : nu τ + profile τ x = ((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      unfold profile; ring
    have e2 : Real.sqrt (((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) =
        ((3 / 2 : ℝ) * x + nu τ ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le]
      norm_num
    rw [e1, e2, hfun]
    have h := ((((hasDerivAt_id' x).const_mul (3 / 2 : ℝ)).add_const
      (nu τ ^ (3 / 2 : ℝ))).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hB.ne')).sub_const (nu τ)
    refine h.congr_deriv ?_
    rw [show (2 / 3 - 1 : ℝ) = -(1 / 3) by norm_num, Real.rpow_neg hB.le]
    ring
