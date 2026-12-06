import OMAStatements.S_arxiv_1801_04214

-- Problem: Heuristics in direction of a p-adic Brauer--Siegel theorem
-- Upstream: formal-conjectures statements/arxiv-1801.04214.lean:0 (declaration OMA.S_arxiv_1801_04214.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have := h 2 2 1 0 1 Nat.prime_two le_rfl squarefree_one
  have hr : ∃ a b : ℤ, (0 : ℤ) = (2 : ℕ) ^ 2 * a ∧
      (if (2 : ℕ) = 2 then a * (1 + 2 ^ (2 * 2 - 2) * a) = (1 : ℤ) * b ^ 2
        else a * (2 + ((2 : ℕ) : ℤ) ^ (2 * 2) * a) = (1 : ℤ) * b ^ 2) :=
    ⟨0, 0, by norm_num, by simp⟩
  have hu := this.2 hr
  rw [Zsqrtd.isUnit_iff_norm_isUnit] at hu
  rw [Int.isUnit_iff] at hu
  simp [Zsqrtd.norm] at hu
