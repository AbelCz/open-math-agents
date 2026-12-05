import OMAStatements.S_mo_255268
import Mathlib

open Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have h : (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow]
    simp only [integral_cos_sq, cos_zero, sin_zero]
    have h1 : sin (2 * π) = 0 := sin_two_pi
    simp [h1]
    ring
  refine ⟨h, fun C hC => ?_⟩
  rw [h] at hC
  have hpi := pi_pos
  nlinarith
