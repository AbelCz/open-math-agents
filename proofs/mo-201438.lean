import OMAStatements.S_mo_201438

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  have h : (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (P - t • (1 : Matrix (Fin n) (Fin n) ℝ))
      = P - (2 * t) • P + (t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_mul, mul_sub, mul_sub, hP]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    rw [two_mul, add_smul]
    abel_nf
    rw [sq]
  rw [h]
  simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
  ring
