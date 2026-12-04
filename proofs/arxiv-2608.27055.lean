import OMAStatements.S_arxiv_2608_27055

-- Problem: How far can symmetry help? Phase transitions and symmetry selection in sparse functional data analysis
-- Upstream: formal-conjectures statements/arxiv-2608.27055.lean:0 (declaration OMA.S_arxiv_2608_27055.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have e1 : ⟪P x, Q x⟫_ℝ = ‖Q x‖ ^ 2 := by
    rw [hP x (Q x), hPQ, ← real_inner_self_eq_norm_sq, hQ x (Q x), hQQ]
  have e2 : ⟪P x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by rw [← hP (P x) y, hPP]
  have e3 : ⟪P x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hQ (P x) y, hQP]
  have e4 : ⟪Q x, P y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hP (Q x) y, hPQ]
  have e5 : ⟪Q x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hQ (Q x) y, hQQ]
  rw [LinearMap.sub_apply, LinearMap.sub_apply, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, e1, e2, e3, e4, e5]
  ring
