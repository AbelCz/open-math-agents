import OMAStatements.S_arxiv_2501_01976
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2501_01976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα hα1 hγ
  have hderiv : ∀ t > 0, HasDerivAt (cumulative α γ) (density α γ t) t := by
    intro t ht
    have hu : 0 < 1 + t / γ := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t / γ) (1 / γ) t := by
      simpa using ((hasDerivAt_id t).div_const γ).const_add 1
    have h2 := (h1.rpow_const (p := α) (Or.inl hu.ne'))
    have h3 := (h2.inv (by positivity)).const_sub 1
    have hfun : cumulative α γ = fun x => 1 - ((fun y : ℝ => (1 + y / γ) ^ α)⁻¹ x) := by
      ext x; simp [cumulative]
    rw [hfun]
    refine h3.congr_deriv ?_
    simp only [density]
    have e1 : (1 + t / γ) ^ (1 + α) = (1 + t / γ) * (1 + t / γ) ^ α := by
      rw [Real.rpow_add hu, Real.rpow_one]
    have e2 : (1 + t / γ) ^ (α - 1) = (1 + t / γ) ^ α / (1 + t / γ) := by
      rw [Real.rpow_sub_one hu.ne']
    have hP : 0 < (1 + t / γ) ^ α := Real.rpow_pos_of_pos hu _
    rw [e1, e2]
    generalize (1 + t / γ) ^ α = P at *
    generalize 1 + t / γ = u at *
    field_simp
  have hlim : Filter.Tendsto (cumulative α γ) Filter.atTop (nhds 1) := by
    have : Filter.Tendsto (fun t : ℝ => 1 + t / γ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.atTop_div_const hγ Filter.tendsto_id)
    have h2 := (tendsto_rpow_neg_atTop hα).comp this
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
    simp only [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    have : 0 ≤ 1 + t / γ := by positivity
    simp [cumulative, Real.rpow_neg this]
  have hc0 : cumulative α γ 0 = 0 := by simp [cumulative]
  have hnn : ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ density α γ t := by
    intro t ht
    have : 0 < 1 + t / γ := by have : 0 < t := ht; positivity
    unfold density; positivity
  have hcont : ContinuousWithinAt (cumulative α γ) (Set.Ici 0) 0 := by
    have : ContinuousOn (cumulative α γ) (Set.Ici 0) := by
      unfold cumulative
      refine continuousOn_const.sub (ContinuousOn.div continuousOn_const ?_ ?_)
      · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inr hα.le)
      · intro x hx
        have : 0 ≤ x := hx
        have : 0 < 1 + x / γ := by positivity
        exact (Real.rpow_pos_of_pos this _).ne'
    exact this 0 (Set.mem_Ici.mpr le_rfl)
  refine ⟨hc0, hderiv, ?_, ?_⟩
  · exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont (fun t ht => hderiv t ht) hnn hlim
  · rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont (fun t ht => hderiv t ht) hnn hlim, hc0]
    norm_num
