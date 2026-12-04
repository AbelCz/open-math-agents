import OMAStatements.S_mo_352172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, by ring⟩
  · have h := ((hasDerivAt_id' t).const_mul (3 : ℝ)).mul_const x
    have h2 := h.const_sub (x ^ 3)
    simpa using h2
  · have h := (hasDerivAt_pow 3 x).fun_sub ((hasDerivAt_id' x).const_mul (3 * t))
    simpa using h
  · have h := ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub_const (3 * t)
    refine h.congr_deriv ?_
    norm_num; ring
