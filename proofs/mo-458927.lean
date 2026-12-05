import OMAStatements.S_mo_458927

-- Problem: Distance between solutions of differential inclusions
-- Upstream: formal-conjectures statements/mo-458927.lean:0 (declaration OMA.S_mo_458927.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, h⟩
  have hs : OMA.S_mo_458927.Solves (fun _ _ => Set.univ) {0} (fun _ => 0) := by
    refine ⟨by simp, fun t _ => ⟨differentiableAt_const _, by simp⟩⟩
  have hs2 : OMA.S_mo_458927.Solves (fun _ _ => Set.univ) {0} (fun t => t) := by
    refine ⟨by simp, fun t _ => ⟨differentiableAt_id, by simp⟩⟩
  have := h _ _ _ _ _ _ hs hs2 1 0 zero_le_one le_rfl (by simp)
  simp [h0 1 zero_le_one] at this
  norm_num at this
