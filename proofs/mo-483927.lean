import OMAStatements.S_mo_483927

-- Problem: Can C have a doppelganger in L(R) with countable automorphism group?
-- Upstream: formal-conjectures statements/mo-483927.lean:0 (declaration OMA.S_mo_483927.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- A continuous ring automorphism of the complex numbers is the identity or conjugation.

theorem OMA.solution : type_of% @OMA.S_mo_483927.main := by
  intro f hf
  have hc : Continuous (f : ℂ →+* ℂ) := hf
  rcases Complex.ringHom_eq_id_or_conj_of_continuous hc with h | h
  · left
    intro z
    have := congrArg (fun g : ℂ →+* ℂ => g z) h
    simpa using this
  · right
    intro z
    have := congrArg (fun g : ℂ →+* ℂ => g z) h
    simpa using this
