import OMAStatements.S_mo_257424

-- Problem: Long exact sequence of free modules and rank inequality
-- Upstream: formal-conjectures statements/mo-257424.lean:0 (declaration OMA.S_mo_257424.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hex
  have hℓ : Module.length R R ≠ ⊤ := Module.length_ne_top
  have hℓ0 : 0 < Module.length R R := Module.length_pos
  have hb : Module.length R (Fin b → R) = (b : ℕ∞) * Module.length R R := by
    simp
  have ha : Module.length R (Fin a → R) = (a : ℕ∞) * Module.length R R := by simp
  have hc : Module.length R (Fin c → R) = (c : ℕ∞) * Module.length R R := by simp
  have hsplit := Module.length_eq_add_of_exact (LinearMap.ker g).subtype (LinearMap.ker g).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have h1 : Module.length R (LinearMap.ker g) ≤ Module.length R (Fin a → R) := by
    have e : LinearMap.ker g = LinearMap.range f := (LinearMap.exact_iff.1 hex)
    have := Module.length_le_of_surjective (f.rangeRestrict) (LinearMap.surjective_rangeRestrict f)
    calc Module.length R (LinearMap.ker g) = Module.length R (LinearMap.range f) :=
          (LinearEquiv.ofEq _ _ e).length_eq
      _ ≤ _ := this
  have h2 : Module.length R ((Fin b → R) ⧸ LinearMap.ker g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective ((LinearMap.ker g).liftQ g le_rfl)
      (by
        rw [← LinearMap.ker_eq_bot]
        exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have h3 : (b : ℕ∞) * Module.length R R ≤ ((a : ℕ∞) + c) * Module.length R R := by
    rw [add_mul, ← ha, ← hc, ← hb, hsplit]
    exact add_le_add h1 h2
  have h4 : (b : ℕ∞) ≤ (a : ℕ∞) + c := (ENat.mul_le_mul_right_iff hℓ0.ne' hℓ).1 h3
  exact_mod_cast h4
