import OMAStatements.S_mo_215296
import Mathlib

open OMA.S_mo_215296 in
theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases h with h | h
    · have : 0 < x ^ 2 := by positivity
      have h3 : 0 < (1 - r ^ 2) * x ^ 2 := mul_pos (by nlinarith) this
      nlinarith [sq_nonneg (y + r * x)]
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (x + r * y), sq_nonneg x, mul_pos this (sub_pos.mpr hr1), mul_pos hr0 hr0]
  · intro x y h
    rcases h with h | h
    · have : 0 < x ^ 2 := by positivity
      have h3 : 0 < (1 - r ^ 2) * x ^ 2 := mul_pos (by nlinarith) this
      nlinarith [sq_nonneg (y - r * x)]
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (x - r * y), sq_nonneg x, mul_pos this (sub_pos.mpr hr1), mul_pos hr0 hr0]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [R] at this
    linarith
  · unfold D
    rw [show (1 : ℝ) + -r = 1 - r by ring, show (1 : ℝ) - -r = 1 + r by ring, add_comm]
