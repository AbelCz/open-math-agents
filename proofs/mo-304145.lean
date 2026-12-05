import OMAStatements.S_mo_304145

open OMA.S_mo_304145 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s hs0 hs1
  have hf : ∀ c x : ℝ, fracConst c s x = 0 := by
    intro c x
    have : ∀ y : ℝ, (2 * c - c - c) / |y| ^ (1 + 2 * s) = 0 := fun y => by ring_nf
    simp only [fracConst, this, integral_zero]
  have hnot : ∀ c : ℝ, c ≠ 0 → ¬ MemLp (fun _ : ℝ => c) 2 volume := by
    intro c hc h
    rw [memLp_const_iff (by norm_num) (by norm_num)] at h
    rcases h with h | h
    · exact hc h
    · simp at h
  refine ⟨hnot 1 one_ne_zero, hnot 2 two_ne_zero, ?_, ?_, ?_⟩
  · simp [hf]
  · simp [hf]
  · simp [hf]
