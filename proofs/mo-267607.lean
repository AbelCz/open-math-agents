import OMAStatements.S_mo_267607

-- Problem: When is a 2D homogenous potential essentially self-adjoint? What about the potential $V(x,y)=x^4+y^4-\lambda x^2y^2$?
-- Upstream: formal-conjectures statements/mo-267607.lean:0 (declaration OMA.S_mo_267607.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · by_contra hc
    push_neg at hc
    have := h 1 1
    simp only [OMA.S_mo_267607.V] at this
    nlinarith
  · simp only [OMA.S_mo_267607.V]
    nlinarith [sq_nonneg (x^2 - y^2), sq_nonneg (x*y), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x*y))]
  · have hc : 0 < lam - 2 := by linarith
    set t : ℝ := 1 + (|M| + 1) / (lam - 2) with ht
    have h1 : 1 ≤ t := by
      have : 0 ≤ (|M| + 1) / (lam - 2) := by positivity
      linarith
    have h2 : t ≤ t ^ 4 := le_self_pow₀ h1 (by norm_num)
    have h3 : (|M| + 1) / (lam - 2) ≤ t := by linarith [ht]
    have h4 : |M| + 1 ≤ (lam - 2) * t := by
      have := (div_le_iff₀ hc).1 h3
      linarith
    refine ⟨t, t, ?_⟩
    simp only [OMA.S_mo_267607.V]
    have : t ^ 4 + t ^ 4 - lam * t ^ 2 * t ^ 2 = -((lam - 2) * t ^ 4) := by ring
    rw [this]
    have h5 : (lam - 2) * t ≤ (lam - 2) * t ^ 4 := mul_le_mul_of_nonneg_left h2 hc.le
    have := neg_abs_le M
    linarith

