import OMAStatements.S_arxiv_2611_18946

-- Problem: A Fast and Accurate Time-Space Decomposition for Unit Commitment With Storage
-- Upstream: formal-conjectures statements/arxiv-2611.18946.lean:0 (declaration OMA.S_arxiv_2611_18946.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have key : ∀ m, m ≤ n → (∑ k ∈ Finset.range m, flow i (start + k + 1)) =
      charge i start - charge i (start + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      have := h i m (by omega)
      have e : start + (m + 1) = start + m + 1 := by ring
      rw [e]
      linarith
  refine ⟨key n le_rfl, fun h2 => ?_⟩
  rw [key n le_rfl, h2, sub_self]
