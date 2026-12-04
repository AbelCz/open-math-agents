import OMAStatements.S_mo_283314

-- Problem: Factorization of linear ordinary differential operators
-- Upstream: formal-conjectures statements/mo-283314.lean:0 (declaration OMA.S_mo_283314.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  refine ⟨fpp - (wp * f t + w t * fp t), hfp.sub (hw.mul hf), ?_⟩
  ring

