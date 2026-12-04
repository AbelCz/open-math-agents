import OMAStatements.S_mo_332592
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha ha1 hε
  have hE : {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} =
      Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, y, ⟨hy0, hya⟩, hxy⟩
      have := (abs_le.mp hxy).2
      exact ⟨h0, h1, by linarith⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, h1⟩, min x a, ⟨le_min h0 ha, min_le_right _ _⟩, ?_⟩
      rw [abs_le]
      constructor
      · have := min_le_left x a
        linarith
      · rcases le_total x a with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
  refine ⟨hE, ?_⟩
  show volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} = _
  rw [hE, Real.volume_Icc, sub_zero]
