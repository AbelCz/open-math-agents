import OMAStatements.S_mo_209075
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => (Real.sin t - Real.cos t + Real.exp (-t))/2)
        ((Real.cos t + Real.sin t + (Real.exp (-t) * (-1)))/2) t := by
      have a := Real.hasDerivAt_sin t
      have b := Real.hasDerivAt_cos t
      have c := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      exact ((a.sub b).add c).div_const 2 |>.congr_deriv (by simp)
    refine h1.congr_deriv ?_
    simp only [m]
    ring
  · simp [m]
  · intro t
    simp [q, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp [q]
    norm_num
  · have h : Tendsto (fun t : ℝ => Real.exp (-t) / 2) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
      simpa using this
    refine h.congr fun t => ?_
    simp only [m, q]
    ring
