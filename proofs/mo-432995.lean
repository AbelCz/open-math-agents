import OMAStatements.S_mo_432995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨fun x y h hxy => ?_, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := h
  rcases hxy with hx | hy
  · have := abs_pos.mpr hx
    have := abs_nonneg y
    rcases le_or_gt 0 x with h1 | h1 <;> rcases le_or_gt 0 y with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_neg, *] <;> omega
  · have := abs_pos.mpr hy
    have := abs_nonneg x
    rcases le_or_gt 0 x with h1 | h1 <;> rcases le_or_gt 0 y with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_neg, *] <;> omega
