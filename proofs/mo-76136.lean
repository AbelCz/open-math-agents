import OMAStatements.S_mo_76136

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  have h := fourierIntegral_gaussian (b := (1:ℂ)) (by simp) (ω:ℂ)
  simpa using h
