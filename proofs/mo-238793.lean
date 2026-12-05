import OMAStatements.S_mo_238793

-- Problem: Complexity of integer programming with added predicates
-- Upstream: formal-conjectures statements/mo-238793.lean:0 (declaration OMA.S_mo_238793.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_238793.main := by
  exact ⟨1, 0, 1, by norm_num, by norm_num, by norm_num⟩

