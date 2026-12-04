import OMAStatements.S_arxiv_2608_28484

-- Problem: An Alexander Polynomial Refinement for Alternating Links, with Trapezoidal Properties
-- Upstream: formal-conjectures statements/arxiv-2608.28484.lean:0 (declaration OMA.S_arxiv_2608_28484.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  unfold Matrix.permanent
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
