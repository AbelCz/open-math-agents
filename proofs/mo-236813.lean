import OMAStatements.S_mo_236813
import Mathlib

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) < (n : ℝ) * ε := by positivity
  have h1 : ∀ E : ℝ, E ≠ 0 →
      deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) E = ((n : ℝ) - 1) * E⁻¹ - 1 := by
    intro E hE
    exact (((Real.hasDerivAt_log hE).const_mul ((n : ℝ) - 1)).sub (hasDerivAt_id' E)).deriv
  have hev : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)
      =ᶠ[𝓝 ((n : ℝ) * ε)] fun E => ((n : ℝ) - 1) * E⁻¹ - 1 := by
    filter_upwards [isOpen_ne.mem_nhds hx.ne'] with E hE using h1 E hE
  have h2 : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1)
      (((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹)) ((n : ℝ) * ε) :=
    ((hasDerivAt_inv hx.ne').const_mul _).sub_const 1
  rw [hev.deriv_eq, h2.deriv]
  have hx2 : (0 : ℝ) < ((n : ℝ) * ε) ^ 2 := by positivity
  constructor
  · field_simp
  · have hval : ((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹) = -(((n : ℝ) - 1) / ((n : ℝ) * ε) ^ 2) := by
      field_simp
    have hnn : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) * ε) ^ 2 := div_nonneg (by linarith) hx2.le
    rw [hval, abs_neg, abs_of_nonneg hnn, div_le_div_iff₀ hx2 (by positivity)]
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith [mul_pos (lt_of_lt_of_le one_pos hn') hε2]
