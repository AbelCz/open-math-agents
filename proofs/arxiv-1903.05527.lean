import OMAStatements.S_arxiv_1903_05527
import Mathlib
-- Credit: @AbelCz
open MeasureTheory Set
open OMA.S_arxiv_1903_05527 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hint : IntegrableOn (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := u) (by linarith)
    refine Integrable.mono' h0 ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx))) (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have : Ioi (0:ℝ) ⊆ Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Ioi 0 := by
      intro t ht
      have ht' : 0 < t := ht
      exact ⟨by simp only [Function.mem_support]; positivity, ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    show 0 ≤ t ^ u * Real.exp (-((t + v) ^ 2) / 2)
    positivity
