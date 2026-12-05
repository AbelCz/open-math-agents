import OMAStatements.S_mo_380342

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hs : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      rw [abs_of_pos h0, abs_of_neg (show x - L < 0 by linarith)] at h2
      rcases min_lt_iff.mp h2 with h | h
      · left; exact ⟨h0, h⟩
      · right; exact ⟨by linarith, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · refine ⟨⟨h0, by linarith⟩, ?_⟩
        rw [abs_of_pos h0]; exact lt_of_le_of_lt (min_le_left _ _) h1
      · have : 0 < x := by linarith
        refine ⟨⟨this, h1⟩, ?_⟩
        rw [abs_of_neg (show x - L < 0 by linarith)]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  rw [hs, MeasureTheory.measure_union]
  · simp only [Real.volume_Ioo]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  · rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.1]
  · exact measurableSet_Ioo
