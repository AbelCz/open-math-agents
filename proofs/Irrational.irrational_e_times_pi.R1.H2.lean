import OMAReductions.R_Irrational_irrational_e_times_pi_R1

-- Step Irrational.irrational_e_times_pi.R1.H2
-- Credit: @AbelCz

theorem OMA.solution : OMA.R_Irrational_irrational_e_times_pi_R1.H2 := by
  intro h
  rintro ⟨q, hq⟩
  apply h
  rw [← hq]
  exact isAlgebraic_algebraMap q
