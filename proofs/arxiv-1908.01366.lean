import OMAStatements.S_arxiv_1908_01366

-- Problem: Stratified Homotopy Theory
-- Upstream: formal-conjectures statements/arxiv-1908.01366.lean:0 (declaration OMA.S_arxiv_1908_01366.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_01366.main := by
  intro P Q _ _ α
  exact ⟨CategoryTheory.Over.mapPullbackAdj _⟩
