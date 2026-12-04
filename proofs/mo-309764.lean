import OMAStatements.S_mo_309764

open Set

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by simp [v], by norm_num [v], fun x hx => ?_, fun x y => ?_⟩
  · simp only [v]
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  · simp only [v, Real.dist_eq]
    have h := abs_abs_sub_abs_le_abs_sub (y - 1) (x - 1)
    have e1 : 1 - |x - 1| - (1 - |y - 1|) = |y - 1| - |x - 1| := by ring
    have e2 : y - 1 - (x - 1) = y - x := by ring
    rw [e1]
    rw [e2] at h
    rw [abs_sub_comm x y]
    exact h
