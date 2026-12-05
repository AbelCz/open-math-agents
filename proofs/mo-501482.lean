import OMAStatements.S_mo_501482

-- Problem: Sufficient conditions for a limit of adjointable squares to be adjointable
-- Upstream: formal-conjectures statements/mo-501482.lean:0 (declaration OMA.S_mo_501482.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_501482 in
theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · intro a b h
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    revert a1 a2 b1 b2
    decide
  · refine ⟨by funext x; rfl, fun a => (a, false), fun a => ((a, false), false), ?_, ?_, ?_⟩
    · intro a x
      obtain ⟨x1, x2⟩ := x
      revert a x1 x2
      decide
    · intro a x
      obtain ⟨⟨x1, x2⟩, x3⟩ := x
      revert a x1 x2 x3
      decide
    · funext a
      revert a
      decide
  · refine ⟨by funext x; rfl, fun a => (false, a), fun a => ((false, a), false), ?_, ?_, ?_⟩
    · intro a x
      obtain ⟨x1, x2⟩ := x
      revert a x1 x2
      decide
    · intro a x
      obtain ⟨⟨x1, x2⟩, x3⟩ := x
      revert a x1 x2 x3
      decide
    · funext a
      revert a
      decide
  · rintro ⟨-, l, r, hl, hr, hfl⟩
    have hl' : l (true, true) = (true, true) := by
      have h1 : l (true, true) ≤ (true, true) := (hl (true, true) (true, true)).2 le_rfl
      have h2 : (true, true) ≤ l (true, true) := (hl (true, true) (l (true, true))).1 le_rfl
      exact le_antisymm h1 h2
    have h3 := congrFun hfl (true, true)
    simp only [Function.comp_apply, id, hl'] at h3
    have h4 : r (true, true) ≤ ((true, true), false) := (hr (true, true) ((true, true), false)).2 le_rfl
    rw [← h3] at h4
    exact absurd h4 (by decide)
