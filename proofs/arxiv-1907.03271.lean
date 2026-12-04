import OMAStatements.S_arxiv_1907_03271

-- Problem: The Principal Representations of Reductive Algebraic Groups with Frobenius Maps
-- Upstream: formal-conjectures statements/arxiv-1907.03271.lean:0 (declaration OMA.S_arxiv_1907_03271.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha _ _ _ _ _ _ hh
  unfold OMA.S_arxiv_1907_03271.titsThree
  nlinarith [mul_nonneg ha hh, sq_nonneg (2 * a - b - c - d + e + f + g - h),
    sq_nonneg (3 * b - c - d - e - f + g + h), sq_nonneg (4 * c - 2 * d - 2 * e + f - g + 2 * h),
    sq_nonneg (2 * d - f - g + 2 * h), sq_nonneg (2 * e - f - g), sq_nonneg (f - g)]
