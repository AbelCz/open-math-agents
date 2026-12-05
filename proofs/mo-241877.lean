import OMAStatements.S_mo_241877

-- Problem: Acyclic extension of free DGA-modules
-- Upstream: formal-conjectures statements/mo-241877.lean:0 (declaration OMA.S_mo_241877.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, b⟩ := x
    simp [OMA.S_mo_241877.coneD, hd, map_add, map_neg]
  · intro x
    obtain ⟨a, b⟩ := x
    simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH, Prod.ext_iff]
  · intro x
    simp [OMA.S_mo_241877.coneD]

