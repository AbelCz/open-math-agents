import OMAStatements.S_mo_31560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hne hA
  have h : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hA a ha)
      · exact h
    · intro hz
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, by rw [hz, mul_zero]⟩
  refine ⟨h, ?_⟩
  rw [h]
  ext z
  simp
