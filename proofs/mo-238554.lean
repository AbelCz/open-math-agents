import OMAStatements.S_mo_238554
import Mathlib

open MeasureTheory Set

open OMA.S_mo_238554 in
theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := (m : ℝ)) (by positivity) hm'
  have e : ∀ x : ℝ, x ^ n * (Real.exp (-x)) ^ m = x ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m : ℝ) * x)) := by
    intro x
    rw [add_sub_cancel_right, Real.rpow_natCast, ← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [e]
  rw [h, Real.Gamma_nat_eq_factorial]
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  field_simp
  rw [← mul_pow, one_div, inv_mul_cancel₀ hm'.ne', one_pow]
