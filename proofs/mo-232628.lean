import OMAStatements.S_mo_232628

-- Problem: Conditions under which the dual function is self-concordant
-- Upstream: formal-conjectures statements/mo-232628.lean:0 (declaration OMA.S_mo_232628.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_232628 in
theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hb s t θ hθ0 hθ1
  unfold dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have h1 : sInf (Set.range (fun x => f x + s * h x)) ≤ f x + s * h x :=
    csInf_le (hb s) ⟨x, rfl⟩
  have h2 : sInf (Set.range (fun x => f x + t * h x)) ≤ f x + t * h x :=
    csInf_le (hb t) ⟨x, rfl⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left h2 hθ0]
