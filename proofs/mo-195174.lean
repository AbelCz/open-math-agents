import OMAStatements.S_mo_195174

-- Problem: A question related to metric Diophantine approximation
-- Upstream: formal-conjectures statements/mo-195174.lean:0 (declaration OMA.S_mo_195174.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_195174.main := by
  intro ξ hξ
  exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ

