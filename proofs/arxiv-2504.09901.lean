import OMAStatements.S_arxiv_2504_09901

-- Problem: On Geometric triangulations of double twist knots
-- Upstream: formal-conjectures statements/arxiv-2504.09901.lean:0 (declaration OMA.S_arxiv_2504_09901.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  have hπ := Real.pi_pos
  refine ⟨![2 / 5 * Real.pi, 1 / 5 * Real.pi, 1 / 5 * Real.pi, 2 / 5 * Real.pi, 1 / 5 * Real.pi, 1 / 5 * Real.pi],
    ![1 / 5 * Real.pi, 1 / 5 * Real.pi, 1 / 5 * Real.pi, 2 / 5 * Real.pi, 1 / 5 * Real.pi, 1 / 5 * Real.pi],
    ![2 / 5 * Real.pi, 3 / 5 * Real.pi, 3 / 5 * Real.pi, 1 / 5 * Real.pi, 3 / 5 * Real.pi, 3 / 5 * Real.pi],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
       refine ⟨by positivity, by positivity, by positivity, by ring⟩)
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
