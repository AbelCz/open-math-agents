import OMAStatements.S_mo_235369
import Mathlib
open OMA.S_mo_235369

lemma H_succ2 (k : ℕ) (x : ℝ) : H (k + 2) x = 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x := rfl

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  induction n with
  | zero =>
    simp [H, Finset.sum_range_one]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : H (n + 1 + 2) x = 2 * x * H (n + 2) x - 2 * ((n : ℝ) + 2) * H (n + 1) x := by
      rw [show n + 1 + 2 = (n + 1) + 2 from rfl, H_succ2]; push_cast; ring
    have e2 : H (n + 1 + 2) y = 2 * y * H (n + 2) y - 2 * ((n : ℝ) + 2) * H (n + 1) y := by
      rw [show n + 1 + 2 = (n + 1) + 2 from rfl, H_succ2]; push_cast; ring
    have e3 : H (n + 2) y = 2 * y * H (n + 1) y - 2 * ((n : ℝ) + 1) * H n y := H_succ2 n y
    have e4 : H (n + 1 + 1) x = H (n + 2) x := rfl
    have e5 : H (n + 1 + 1) y = H (n + 2) y := rfl
    simp only [e1, e2, e4, e5, Nat.factorial_succ, pow_succ]
    push_cast
    rw [e3]
    field_simp
    ring
