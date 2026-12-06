import OMAStatements.S_arxiv_2102_07529

-- Problem: A Bar-Natan homotopy type
-- Upstream: formal-conjectures statements/arxiv-2102.07529.lean:0 (declaration OMA.S_arxiv_2102_07529.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ bottom left right top h1 h2 h3 h4
  unfold OMA.S_arxiv_2102_07529.surgery at h1 h2 h3 h4
  unfold OMA.S_arxiv_2102_07529.signAdjustment
  cases a <;> cases b <;> cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m₄ <;> simp at h1 h2 h3 h4 ⊢ <;> first | omega | decide
