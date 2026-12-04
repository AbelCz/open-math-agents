import OMAStatements.S_mo_441390

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    nlinarith [h1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h2]
