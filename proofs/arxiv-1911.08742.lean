import OMAStatements.S_arxiv_1911_08742

-- Problem: On Galois extensions with prescribed decomposition groups
-- Upstream: formal-conjectures statements/arxiv-1911.08742.lean:0 (declaration OMA.S_arxiv_1911_08742.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro h
  obtain ⟨x, y, -, -, h3⟩ := h 3 1 3 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) 3 (by norm_num)
  apply h3
  exact ⟨x + 2 * y + 1, by push_cast; ring⟩
