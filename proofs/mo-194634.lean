import OMAStatements.S_mo_194634

-- Problem: Stationarity of Brownian motion with drift
-- Upstream: formal-conjectures statements/mo-194634.lean:0 (declaration OMA.S_mo_194634.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have := (h.neg.exp).const_mul c
  have e : -d * (c * Real.exp (-φ x)) = c * (Real.exp (-φ x) * -d) := by ring
  rw [e]
  exact this
