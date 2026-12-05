import OMAStatements.S_mo_240464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push_neg at hc
  obtain ⟨hc1, hc2⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination (-f) * hc1 + e * hc2
  have hc' : c * (e * h - f * g) = 0 := by linear_combination (-h) * hc1 + g * hc2
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h2
  have hc0 : c = 0 := (mul_eq_zero.mp hc').resolve_right h2
  apply h1
  rw [ha0, hc0]; ring
