import OMAStatements.S_mo_319896

-- Problem: Does the Hurwitz action of the braid group on rank-into-rank embeddings tend to increase the critical points?
-- Upstream: formal-conjectures statements/mo-319896.lean:0 (declaration OMA.S_mo_319896.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  have fe : ∀ (x : Fin n → X) (a b : ℕ) (ha : a < n) (hb : b < n), a = b → x ⟨a, ha⟩ = x ⟨b, hb⟩ := by
    intro x a b ha hb h; subst h; rfl
  constructor
  · intro i h x
    funext ⟨j, hj⟩
    simp only [OMA.S_mo_319896.s]
    split_ifs <;> first
      | (exfalso; omega)
      | rfl
      | exact hd _ _ _
      | exact (hd _ _ _).symm
      | exact fe _ _ _ _ _ (by omega)
      | (congr 1 <;> first | exact fe _ _ _ _ _ (by omega) | (congr 1 <;> first | exact fe _ _ _ _ _ (by omega) | skip))
  · intro i j hi hj x hij
    funext ⟨k, hk⟩
    simp only [OMA.S_mo_319896.s]
    split_ifs <;> first
      | (exfalso; omega)
      | rfl
      | exact fe _ _ _ _ _ (by omega)
      | (congr 1 <;> first | exact fe _ _ _ _ _ (by omega) | (congr 1 <;> first | exact fe _ _ _ _ _ (by omega) | skip))
