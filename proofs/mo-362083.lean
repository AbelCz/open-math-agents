import OMAStatements.S_mo_362083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨h, ?_, ?_⟩
  · rw [h]; norm_num
  · rw [h]
    intro h2
    have : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]; simp
    have e : -(2 : ℝ) * (1 / 2 - 1) = 1 := by norm_num
    rw [e, this] at h2
    have : Real.exp (-2) < 1 := (Real.exp_lt_one_iff.2 (by norm_num))
    linarith
