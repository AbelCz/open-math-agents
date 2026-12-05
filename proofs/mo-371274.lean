import OMAStatements.S_mo_371274

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have hPY : ((X+W) * B * (X+W).transpose) * (X+W) = X + W := by
    calc ((X+W) * B * (X+W).transpose) * (X+W) = (X+W) * (B * ((X+W).transpose * (X+W))) := by
          simp only [Matrix.mul_assoc]
      _ = X + W := by rw [h, Matrix.mul_one]
  have e : ((X+W) * B * (X+W).transpose) * X =
      ((X+W) * B * (X+W).transpose) * (X + W) - ((X+W) * B * (X+W).transpose) * W := by
    rw [← Matrix.mul_sub]; congr 1; abel
  rw [e, hPY]
