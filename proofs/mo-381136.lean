import OMAStatements.S_mo_381136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun u : ℝ => r + u) 1 0 := (hasDerivAt_id (0:ℝ)).const_add r
    have h2 := (hasDerivAt_const (0:ℝ) (n : ℝ)).div h1 (by simpa using hr.ne')
    refine h2.congr_deriv ?_
    simp
  · intro u hu
    have hr' : r ≠ 0 := hr.ne'
    field_simp
    ring
