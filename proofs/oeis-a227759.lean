import OMAStatements.S_oeis_a227759

-- Problem: A227759: Numbers n such that A227758(n) = sigma(sigma(n)) - sigma(n) - n < 0, where sigma(n) = A000203(n) = sum of the divisors of n.
-- Upstream: formal-conjectures statements/oeis-a227759.lean:0 (declaration OMA.S_oeis_a227759.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a227759.main := by
  sorry

