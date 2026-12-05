import OMAStatements.S_mo_330474

-- Problem: Selfsimilar lattices in $\mathbb R^d$
-- Upstream: formal-conjectures statements/mo-330474.lean:0 (declaration OMA.S_mo_330474.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg b]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a]
  refine ⟨fun m n => by ring, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · have hmn' : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg n]
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg m]
    have : (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 = (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) := by ring
    rw [this]; nlinarith
  · have hm : (a ^ 2 + b ^ 2) * m = 0 := by linear_combination a * h1 + b * h2
    have hn : (a ^ 2 + b ^ 2) * n = 0 := by linear_combination a * h2 - b * h1
    exact ⟨(mul_eq_zero.mp hm).resolve_left hpos.ne', (mul_eq_zero.mp hn).resolve_left hpos.ne'⟩

