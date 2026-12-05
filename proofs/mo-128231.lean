import OMAStatements.S_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c h1 h2 h3 x y h
  apply le_antisymm (h1 x y)
  have := h3 (φ x) (φ y)
  rw [h2, h2] at this
  have e : |I x + c - (I y + c)| = |I x - I y| := by ring_nf
  rw [e, h] at this
  exact this
