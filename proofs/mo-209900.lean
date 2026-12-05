import OMAStatements.S_mo_209900

-- Problem: Uniform convergence of Fourier (orthonormal) expansion of series
-- Upstream: formal-conjectures statements/mo-209900.lean:0 (declaration OMA.S_mo_209900.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hF hlim hunif
  have h := hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (f' := D) (g := fun x : ℝ => |x|) (g' := g)
    (l := Filter.atTop) (x := 0) hunif
    (Filter.Eventually.of_forall fun n => hF n.1 n.2)
    (Filter.Eventually.of_forall fun y => hlim y)
  exact not_differentiableAt_abs_zero h.differentiableAt

