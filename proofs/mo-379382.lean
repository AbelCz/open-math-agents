import OMAStatements.S_mo_379382

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    linear_combination (-4 * a) * h1 + (b + 2 * a * r) * h2
  · intro h
    have h2 : (2 : ℂ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
    refine ⟨-b / (2 * a), ?_, ?_⟩
    · field_simp
      linear_combination (-1 : ℂ) * h
    · field_simp
      ring
