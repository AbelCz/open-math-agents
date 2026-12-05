import OMAStatements.S_mo_396775

theorem OMA.solution : type_of% @OMA.S_mo_396775.main := by
  intro x y hx hy
  rcases le_total x y with h | h
  · have hl : Real.log x ≤ Real.log y := Real.log_le_log hx h
    rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]
    rw [show -(-(Real.log x - Real.log y)) = Real.log x - Real.log y by ring, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
  · have hl : Real.log y ≤ Real.log x := Real.log_le_log hy h
    rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [show -(Real.log x - Real.log y) = Real.log y - Real.log x by ring, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hy]
