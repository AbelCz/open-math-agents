import OMAStatements.S_arxiv_2211_09026

-- Problem: The classification of $ω$-Lie algebras
-- Upstream: formal-conjectures statements/arxiv-2211.09026.lean:0 (declaration OMA.S_arxiv_2211_09026.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm A B, Matrix.trace_one] at ht
  simp only [smul_eq_mul, Fintype.card_fin] at ht
  have h1 : a * A.trace + b * B.trace = (n : ℂ) := by linear_combination ht
  refine ⟨h1, ?_⟩
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  rw [hc.1, hc.2] at h1
  simp at h1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact this h1.symm
