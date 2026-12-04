import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_succ_X_mul, map_sub, coeff_mk, coeff_mk,
        coeff_one, if_neg (Nat.succ_ne_zero m), Nat.factorial_succ]
      push_cast
      ring
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [mul_comm 2 X, mul_assoc, coeff_succ_X_mul, two_mul, map_add, coeff_rescale, coeff_mk,
        map_sub, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero m)]
      have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have h4 : (4 : ℚ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
      rw [this, pow_succ, pow_add, h4]
      ring
