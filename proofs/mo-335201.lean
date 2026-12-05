import OMAStatements.S_mo_335201

-- Problem: Mysterious identity in cosimplicial $R$-module with Lie brackets
-- Upstream: formal-conjectures statements/mo-335201.lean:0 (declaration OMA.S_mo_335201.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h0 h1 hb hr a b
  have e := hr (d₀ a) b
  rw [h0, hb, hb, h0, h1] at e
  have e2 : ba a b = ba a b + ba a b := by
    have := hr (d₀ a) b
    rw [h0, hb, hb, h0, h0, h1] at this
    exact this
  simpa using e2

