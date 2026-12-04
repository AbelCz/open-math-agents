import OMAStatements.S_arxiv_2601_14193

-- Problem: Translation invariant curvature measures of convex bodies
-- Upstream: formal-conjectures statements/arxiv-2601.14193.lean:0 (declaration OMA.S_arxiv_2601_14193.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  have key := banach_steinhaus (g := fun μ : M => (μ : ZeroAtInftyContinuousMap X ℂ →L[ℂ] ℂ))
    (fun x => by
      obtain ⟨C, hC⟩ := h x
      exact ⟨C, fun i => hC i.1 i.2⟩)
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩
