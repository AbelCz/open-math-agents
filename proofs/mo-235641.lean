import OMAStatements.S_mo_235641

-- Problem: A question about probabilistic graphical models
-- Upstream: formal-conjectures statements/mo-235641.lean:0 (declaration OMA.S_mo_235641.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  have e1 : ∀ (r : I → J → ℝ), (∑ i, ∑ j, r i j * B j k) = ∑ j, (∑ i, r i j) * B j k := by
    intro r
    rw [Finset.sum_comm]
    simp [Finset.sum_mul]
  rw [e1 (fun i j => p i * A i j), e1 (fun i j => q i * C i j)]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j])
