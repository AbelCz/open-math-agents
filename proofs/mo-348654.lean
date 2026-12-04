import OMAStatements.S_mo_348654
import Mathlib

namespace Fab3
open OMA.S_mo_348654
open scoped Matrix

theorem cont (α : ℝ) : Continuous (fun t : ℝ => axisRotation (t * α)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> fun_prop

theorem orth (θ : ℝ) : (axisRotation θ)ᵀ * axisRotation θ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    first | linarith [h] | ring

theorem det1 (θ : ℝ) : (axisRotation θ).det = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [Matrix.det_fin_three]
  simp [axisRotation]
  nlinarith [h]

theorem comm (a b : ℝ) : axisRotation a * axisRotation b = axisRotation b * axisRotation a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem zero1 : axisRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation, Matrix.one_apply]

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  exact ⟨Fab3.cont α, Fab3.cont β, Fab3.zero1, fun t =>
    ⟨Fab3.orth _, Fab3.det1 _, Fab3.orth _, Fab3.det1 _, Fab3.comm _ _⟩⟩
