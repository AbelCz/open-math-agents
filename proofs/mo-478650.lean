import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have h0 := h 0 le_rfl
  have h1 := h 1 zero_le_one
  have hg : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi (0:ℝ))
    simpa using this
  have hle : ∀ y ∈ Ioi (0:ℝ), Real.exp (-y - y ^ 2) ≤ Real.exp (-y ^ 2) := by
    intro y hy
    exact Real.exp_le_exp.mpr (by have : (0:ℝ) < y := hy; linarith)
  have hf : IntegrableOn (fun y : ℝ => Real.exp (-y - y ^ 2)) (Ioi 0) := by
    refine hg.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hle y hy
  have hlt : ∫ y in Ioi (0:ℝ), Real.exp (-y - y ^ 2) < ∫ y in Ioi (0:ℝ), Real.exp (-y ^ 2) := by
    have hd : 0 < ∫ y in Ioi (0:ℝ), (Real.exp (-y ^ 2) - Real.exp (-y - y ^ 2)) := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioi (0:ℝ) ⊆ Function.support (fun y : ℝ => Real.exp (-y ^ 2) - Real.exp (-y - y ^ 2)) := by
          intro y hy
          have hy' : (0:ℝ) < y := hy
          have : Real.exp (-y - y ^ 2) < Real.exp (-y ^ 2) := Real.exp_lt_exp.mpr (by linarith)
          simp only [Function.mem_support]; linarith
        refine lt_of_lt_of_le ?_ (measure_mono (μ := volume.restrict (Ioi (0:ℝ))) hsub)
        rw [Measure.restrict_apply_self]; simp
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        simp only [Pi.zero_apply]; linarith [hle y hy]
      · exact hg.sub hf
    rw [integral_sub hg hf] at hd
    linarith
  have e0 : ∫ y in Ioi (0:ℝ), Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      = ∫ y in Ioi (0:ℝ), Real.exp (-y ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [← Real.exp_add]; congr 1; ring
  have e1 : ∫ y in Ioi (0:ℝ), Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      = Real.exp (-1/2) * ∫ y in Ioi (0:ℝ), Real.exp (-y - y ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [← Real.exp_add]; congr 1; ring
  rw [e0] at h0
  rw [e1] at h1
  have h2 : Real.exp (-1/2) * ∫ y in Ioi (0:ℝ), Real.exp (-y - y ^ 2)
      = Real.exp (-1/2) * (∫ y in Ioi (0:ℝ), Real.exp (-y ^ 2)) := by
    rw [h1, h0]; simp; ring
  have := mul_left_cancel₀ (Real.exp_pos _).ne' h2
  linarith
