import OMAStatements.S_mo_507683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507683.main := by
  refine ⟨Unit, inferInstance, inferInstance, {1}, ⊤, ?_, ?_, ?_, 1, 0, one_pos, ?_⟩
  · intro g _
    simp
  · intro g
    exact ⟨0, [], by simp, Subsingleton.elim _ _, rfl⟩
  · intro g
    exact Set.toFinite _
  · intro n hn
    have h0 : ∀ g : Unit, OMA.S_mo_507683.wordLength ({1} : Finset Unit) g = 0 := by
      intro g
      have : (0 : ℕ) ∈ OMA.S_mo_507683.wordSizes ({1} : Finset Unit) g :=
        ⟨[], by simp, Subsingleton.elim _ _, rfl⟩
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le this)
    have he : {g : Unit | OMA.S_mo_507683.wordLength ({1} : Finset Unit) g = n} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rw [h0 g]
      omega
    unfold OMA.S_mo_507683.growth
    rw [he, Set.image_empty, csSup_empty]
    exact bot_le
