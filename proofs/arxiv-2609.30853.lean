import OMAStatements.S_arxiv_2609_30853

-- Problem: Faster Linear Programming with $\sqrt{\mathrm{rank}}$ Linear System Solves
-- Upstream: formal-conjectures statements/arxiv-2609.30853.lean:0 (declaration OMA.S_arxiv_2609_30853.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hpos h0 hrec n
  have h0' : e 0 ≤ 1 / 8 := by
    refine le_trans h0 ?_
    norm_num [zpow_neg]
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : e n ≤ 1 / 8 := by
      have : (1 / 2 : ℝ) ^ n * e 0 ≤ 1 * e 0 := mul_le_mul_of_nonneg_right hp1 (hpos 0)
      linarith
    have h2 : e (n + 1) ≤ 4 * (e n) ^ 2 := hrec n
    have h3 : 4 * (e n) ^ 2 ≤ (1 / 2) * e n := by nlinarith [hpos n]
    rw [pow_succ]
    nlinarith [hpos n]
