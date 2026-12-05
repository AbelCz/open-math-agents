import OMAStatements.S_mo_214942
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  set c : ℝ := 1 / (4 * t) with hc
  have hc0 : 0 < c := by positivity
  have h1 : Tendsto (fun y : ℝ => y ^ m * Real.exp (-(c * y))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop hc0)
    have h2 := this.const_mul (c ^ m)⁻¹
    simp only [mul_zero] at h2
    refine h2.congr fun y => ?_
    simp only [Function.comp, id, mul_pow]
    field_simp
  have h3 : Tendsto (fun y : ℝ => y ^ m * Real.exp (-(y ^ 2) / (4 * t))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with y hy
      positivity
    · filter_upwards [eventually_ge_atTop 1] with y hy
      have hy0 : 0 ≤ y ^ m := by positivity
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hy0
      have : -(y ^ 2) / (4 * t) = -(c * y ^ 2) := by rw [hc]; ring
      rw [this]
      have : y ≤ y ^ 2 := by nlinarith
      nlinarith
  have h4 := (h3.comp (tendsto_norm_cocompact_atTop (E := ℝ))).div_const (Real.sqrt (4 * Real.pi * t))
  simp only [zero_div] at h4
  refine h4.congr fun x => ?_
  simp only [Function.comp, Real.norm_eq_abs, sq_abs]
  ring
