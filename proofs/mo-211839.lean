import OMAStatements.S_mo_211839

-- Problem: Stratification of Grassmanian by coordinate hyperplanes
-- Upstream: formal-conjectures statements/mo-211839.lean:0 (declaration OMA.S_mo_211839.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0, 1, 0, -c / a], ![0, 0, a, b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have h1 := h 1
    have h2 := h 2
    simp at h1 h2
    exact ⟨h1, by rcases h2 with h2 | h2 <;> simp_all⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp; field_simp
