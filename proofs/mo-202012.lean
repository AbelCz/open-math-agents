import OMAStatements.S_mo_202012
import Mathlib

open OMA.S_mo_202012 in
theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 2 * Real.log 2 ^ 2 < Real.log 3 * (Real.log 2 + K) := by
    have e : Real.log 3 / Real.log 2 * (1 + K / Real.log 2)
        = Real.log 3 * (Real.log 2 + K) / Real.log 2 ^ 2 := by
      field_simp
    rw [e, lt_div_iff₀ (by positivity)] at h
    linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb]
  linarith
