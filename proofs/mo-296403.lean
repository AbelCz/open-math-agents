import OMAStatements.S_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p h0 h1
  refine ⟨fun c => ?_, ?_⟩
  · rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      rcases abs_cases (1 - c) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases c with ⟨b, _⟩ | ⟨b, _⟩ <;>
        rw [a, b] <;> nlinarith
    · rw [min_eq_right h]
      rcases abs_cases (1 - c) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases c with ⟨b, _⟩ | ⟨b, _⟩ <;>
        rw [a, b] <;> nlinarith
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by simp [min_eq_left h]⟩
    · exact ⟨1, by simp [min_eq_right h]⟩
