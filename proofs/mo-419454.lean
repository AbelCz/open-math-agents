import OMAStatements.S_mo_419454

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.S_mo_419454.I, Ideal.mem_span_singleton]
    exact ⟨⟨1, 0⟩, by ext <;> simp⟩
  · decide
  · rw [OMA.S_mo_419454.I, Ideal.mem_span_singleton]
    rintro ⟨z, hz⟩
    have h := congrArg Zsqrtd.norm hz
    rw [Zsqrtd.norm_mul] at h
    have h1 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by decide
    have h2 : Zsqrtd.norm (((Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) : GaussianInt)) - ((Zsqrtd.norm (1 : GaussianInt) : GaussianInt))) = 144 := by decide
    rw [h1, h2] at h
    omega
