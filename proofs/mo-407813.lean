import OMAStatements.S_mo_407813
import Mathlib

open OMA.S_mo_407813 in
theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have h1 : ∀ y, HasDerivAt Real.tanh (1 - (Real.tanh y)^2) y := by
    intro y
    have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have this := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc
    have e : Real.tanh = Real.sinh / Real.cosh :=
      funext (fun z => Real.tanh_eq_sinh_div_cosh z)
    rw [← e] at this
    refine this.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have h2 : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
    field_simp
  refine ⟨h1 x, ?_⟩
  have := ((h1 x).pow 2).const_sub 1
  refine this.congr_deriv ?_
  norm_num
