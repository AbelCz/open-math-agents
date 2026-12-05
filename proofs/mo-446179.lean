import OMAStatements.S_mo_446179

-- Problem: Complete Lie algebras and its nilradical
-- Upstream: formal-conjectures statements/mo-446179.lean:0 (declaration OMA.S_mo_446179.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨⟨fun h => ?_, ?_⟩, fun a b => ⟨fun h => ⟨?_, ?_⟩, ?_⟩, fun a b => ?_⟩
  · have := h 1 0 0 1
    simp only [Prod.mk.injEq] at this
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨rfl, rfl⟩ a b c d
    simp only [Prod.mk.injEq]
    constructor <;> ring
  · have := h 0 1; linarith
  · have := h 1 0; linarith
  · rintro ⟨rfl, rfl⟩ c d; ring
  · congr 1; ring

