import OMAStatements.S_arxiv_2207_08423

-- Problem: On the necessity of sufficient LMI conditions for time-delay systems arising from Legendre approximation
-- Upstream: formal-conjectures statements/arxiv-2207.08423.lean:0 (declaration OMA.S_arxiv_2207_08423.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_leg (k : ℕ) (y : ℝ) :
    OMA.S_arxiv_2207_08423.legendre k (1 - y)
      = (-1) ^ k * OMA.S_arxiv_2207_08423.legendre k y := by
  unfold OMA.S_arxiv_2207_08423.legendre
  have h : 1 - (1 - y) = y := by ring
  rw [h]
  exact Polynomial.shiftedLegendre_eval_symm k y

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  have e1 : (h - b) / (2 * h) = 1 - (h + b) / (2 * h) := by
    field_simp
    ring
  have e2 : (h + a) / (2 * h) = 1 - (h - a) / (2 * h) := by
    field_simp
    ring
  unfold OMA.S_arxiv_2207_08423.kernel
  rw [e1, e2]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [OMA.fab_leg, OMA.fab_leg]
  have h3 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (2 * (k : ℝ) + 1) * OMA.S_arxiv_2207_08423.legendre k ((h - a) / (2 * h))
    * OMA.S_arxiv_2207_08423.legendre k ((h + b) / (2 * h)) * (-h3)
