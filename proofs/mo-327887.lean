import OMAStatements.S_mo_327887
import Mathlib

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have h2 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-(1 + y) / 4)) 1 := by fun_prop
  have h3 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 - y| / 4)) 1 := by
    have he : (fun y : ℝ => Real.exp (-|1 - y| / 4)) =ᶠ[𝓝 1]
        fun y => OMA.S_mo_327887.displayed y - Real.exp (-(1 + y) / 4) := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 1 by norm_num)] with y hy
      unfold OMA.S_mo_327887.displayed
      rw [abs_of_pos (by linarith : 0 < 1 + y)]; ring
    exact (h.sub h2).congr_of_eventuallyEq he
  have h4 : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) 1 := by
    have h := (h3.log (by positivity)).const_mul (-4)
    have e : (fun y : ℝ => |1 - y|) =
        fun y => -4 * Real.log (Real.exp (-|1 - y| / 4)) := by
      funext y; rw [Real.log_exp]; ring
    rw [e]; exact h
  have h5 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have h6 : DifferentiableAt ℝ (fun x : ℝ => 1 - x) 0 := by fun_prop
    have h7 : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) ((fun x : ℝ => 1 - x) 0) := by
      simpa using h4
    have e : (fun x : ℝ => |x|) = (fun y : ℝ => |1 - y|) ∘ (fun x : ℝ => 1 - x) := by
      funext x; simp
    rw [e]; exact h7.comp 0 h6
  exact not_differentiableAt_abs_zero h5
