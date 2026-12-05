import OMAStatements.S_mo_236687

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro g z hz h
    have : (g - 1) * z = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact sub_eq_zero.mp h1
    · exact absurd h1 hz
  · exact ⟨-1, by simp, by
      intro h
      have := congrArg Complex.re h
      norm_num at this, by simp⟩
  · intro x y v w
    have h1 : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => y + t * w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add y
    have := ((h1.pow 2).add (h2.pow 2)).div_const 2
    refine this.congr_deriv ?_
    simp
    ring
