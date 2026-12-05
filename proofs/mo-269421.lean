import OMAStatements.S_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [R]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp only [S]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp only [R]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp only [S]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [R, Matrix.det_diagonal, Fin.prod_univ_succ]
  · simp [S, Matrix.det_diagonal, Fin.prod_univ_succ]
  · simp [R, S, Matrix.det_diagonal, Fin.prod_univ_succ]
