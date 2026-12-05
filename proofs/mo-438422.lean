import OMAStatements.S_mo_438422
import Mathlib

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    have : 0 < 4 * Real.pi * t := by positivity
    positivity
  have hlt : Real.exp (-((x + y) ^ 2) / (4 * t)) < Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_lt_exp.mpr
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_pos hx hy]
  have h1 : G t (x + y) < G t (x - y) := by
    unfold G
    exact mul_lt_mul_of_pos_left hlt hc
  have h2 : 0 < G t (x + y) := by
    unfold G
    positivity
  constructor <;> linarith
