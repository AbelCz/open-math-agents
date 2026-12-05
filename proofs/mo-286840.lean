import OMAStatements.S_mo_286840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ h0 h1
  have hp : 0 < p := h0
  have hq : 0 < 1 - p := by linarith
  have e1 : a₁ + b₂ - 2 = (a₁ - 1) + (b₂ - 1) := by ring
  have e2 : b₁ + a₂ - 2 = (b₁ - 1) + (a₂ - 1) := by ring
  rw [e1, e2]
  simp only [Real.rpow_eq_pow] at *
  rw [Real.rpow_add hp, Real.rpow_add hq]
  ring
