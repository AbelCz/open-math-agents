import OMAStatements.S_arxiv_1909_00459

-- Problem: Solutions to kinetic-type evolution equations: beyond the boundary case
-- Upstream: formal-conjectures statements/arxiv-1909.00459.lean:0 (declaration OMA.S_arxiv_1909_00459.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1909_00459 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h5 := h 5 (by norm_num) (Real.exp 1) (Real.exp 1) he.le he.le
  unfold f at h5
  have e1 : Real.posLog (Real.exp 1) = 1 := by
    rw [Real.posLog_eq_log (by rw [abs_of_pos he]; exact he1), Real.log_exp]
  have e2 : Real.posLog (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; linarith), ← two_mul,
      Real.log_mul (by norm_num) he.ne', Real.log_exp]
  have r : ∀ x : ℝ, x ^ (5 : ℝ) = x ^ (5 : ℕ) := fun x => by
    rw [← Real.rpow_natCast]; norm_num
  rw [e1, e2, r, r, r, one_pow] at h5
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hv : (1.69 : ℝ) ^ 5 ≤ (Real.log 2 + 1) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have hu : (Real.log 2) ^ 5 ≤ (0.7 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 5
  norm_num at hv hu
  have hb : 0 < 2 * (1 + (Real.log 2 + 1) ^ 5) - 8 * (1 + (Real.log 2) ^ 5) := by linarith
  have := mul_pos he hb
  nlinarith [this]
