import OMAStatements.S_mo_433010

-- Problem: Ring homomorphisms from the commutative ring into $\mathbb{Z}_2$
-- Upstream: formal-conjectures statements/mo-433010.lean:0 (declaration OMA.S_mo_433010.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hc : chars = {φ : A → ZMod 2 | (∀ a b, φ (a + b) = φ a + φ b) ∧ ∀ a b, φ (a * b) = φ a * φ b} := by
    ext φ
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨fun a b => map_add f a b, fun a b => map_mul f a b⟩
    · rintro ⟨h1, h2⟩
      have h0 : φ 0 = 0 := by
        have := h1 0 0
        simpa using this
      exact ⟨{ toFun := φ, map_zero' := h0, map_add' := h1, map_mul' := h2 }, rfl⟩
  have hcl : IsClosed chars := by
    rw [hc]
    simp only [Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
      (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
    · exact isClosed_eq (continuous_apply _) (by fun_prop)
    · exact isClosed_eq (continuous_apply _) (by fun_prop)
  refine ⟨hcl, hcl.isCompact, ?_⟩
  intro f g h
  apply DFunLike.ext
  intro a
  have := Set.ext_iff.mp h a
  simp only [Set.mem_setOf_eq] at this
  generalize f a = x at *
  generalize g a = y at *
  revert x y
  decide

