import OMAStatements.S_mo_270683
import Mathlib

open OMA.S_mo_270683 in
theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    show a * x - 1 < a * y - 1
    nlinarith
  · intro x hx
    have hs := Real.sqrt_nonneg x
    refine ⟨by nlinarith, by linarith, by linarith⟩
  · have h : (fun x : ℝ => (a * x - 1) / x) =ᶠ[Filter.atTop] fun x => a - x⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      field_simp
    refine (Filter.Tendsto.congr' h.symm ?_)
    simpa using (tendsto_const_nhds (x := a)).sub tendsto_inv_atTop_zero
