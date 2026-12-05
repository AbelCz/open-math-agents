import OMAStatements.S_mo_228147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have h6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr
  have : (r ^ 3 * y) ^ 2 = (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c ↔
      r ^ 6 * y ^ 2 = r ^ 6 * (x ^ 3 + b * x + c) := by
    constructor <;> intro h <;> linear_combination h
  rw [this]
  exact mul_right_inj' h6
