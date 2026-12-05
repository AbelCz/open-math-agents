import OMAStatements.S_mo_309764

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by simp [v], by norm_num [v], ?_, ?_⟩
  · intro x hx
    have h : |x - 1| = 1 - x := by rw [abs_of_nonpos (by linarith [hx.2])]; ring
    simp [v, h]
  · intro x y
    simp only [v, Real.dist_eq]
    have := abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
    calc |1 - |x - 1| - (1 - |y - 1|)| = |(|y - 1| - |x - 1|)| := by ring_nf
      _ ≤ |(y - 1) - (x - 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x - y| := by rw [abs_sub_comm]; ring_nf
