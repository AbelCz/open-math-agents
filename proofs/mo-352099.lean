import OMAStatements.S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  refine ⟨fun i => ?_, ?_, fun i j => by simp⟩
  · simp only [r]; positivity
  · intro i j hij
    have hm : ((r i, 0) : ℝ × ℝ) ∈ C i := by simp [C]
    rw [hij] at hm
    simp only [C, Set.mem_setOf_eq] at hm
    have hi : (0:ℝ) < r i := by simp only [r]; positivity
    have hj : (0:ℝ) < r j := by simp only [r]; positivity
    have : r i = r j := by nlinarith
    apply Fin.ext
    simp only [r] at this
    exact_mod_cast (by linarith : ((i.val:ℕ):ℝ) = (j.val:ℝ))
