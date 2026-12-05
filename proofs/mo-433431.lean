import OMAStatements.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    simpa using h
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, by simpa using hc⟩
    · rintro ⟨c, hc⟩; exact ⟨c, by simpa using hc⟩
  · intro h
    have := @h 0 1 (by decide)
    revert this; decide
