import OMAStatements.S_mo_365106

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  intro X Y
  have h2X : X ^ 2 = X * X := pow_two X
  have h2Y : Y ^ 2 = Y * Y := pow_two Y
  have h3X : X ^ 3 = X * X * X := by rw [pow_succ, pow_two]
  have h3Y : Y ^ 3 = Y * Y * Y := by rw [pow_succ, pow_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2X, h2Y]; ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [h2X]; intro h
    have := congrFun (congrFun h 3) 0
    simp [X, Matrix.mul_apply, Fin.sum_univ_four] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [h3X]; ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [h3Y]; ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_four]
