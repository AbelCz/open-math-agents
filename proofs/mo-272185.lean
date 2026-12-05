import OMAStatements.S_mo_272185

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y h
  have e : (Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U) = Uᴴ * (Yᴴ * Y) * U := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, h, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]
