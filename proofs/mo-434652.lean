import OMAStatements.S_mo_434652
import Mathlib

namespace Fab3

open MeasureTheory ProbabilityTheory Set Filter

theorem exists_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ q : ℝ → ℝ, Measurable q ∧ (volume.restrict (Icc (0:ℝ) 1)).map q = μ := by
  classical
  set F : ℝ → ℝ := fun x => cdf μ x with hF
  have hmono : Monotone F := monotone_cdf μ
  have hgal0 : ∀ u : ℝ, 0 < u → u < 1 → ∀ x : ℝ, (sInf {y | u ≤ F y} ≤ x ↔ u ≤ F x) := by
    intro u hu0 hu1 x
    have hne : ({y | u ≤ F y} : Set ℝ).Nonempty := by
      obtain ⟨y, hy⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu1)).exists
      exact ⟨y, hy.le⟩
    have hbdd : BddBelow ({y | u ≤ F y} : Set ℝ) := by
      obtain ⟨b, hb⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu0))
      refine ⟨b, fun y hy => ?_⟩
      by_contra hlt
      push Not at hlt
      have := hb y hlt.le
      exact absurd hy (not_le.mpr this)
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have hcont : ContinuousWithinAt F (Ici x) x := (cdf μ).right_continuous x
      have hev : ∀ᶠ y in nhdsWithin x (Ici x), F y < u := hcont.eventually (gt_mem_nhds hlt)
      obtain ⟨b, hb, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
      have hb' : x < b := hb
      have hy : F ((x + b) / 2) < u := hsub ⟨by linarith, by linarith⟩
      have hlb : (x + b) / 2 ≤ sInf {y | u ≤ F y} := by
        apply le_csInf hne
        intro s hs
        by_contra hslt
        push Not at hslt
        have := hmono hslt.le
        exact absurd (le_trans hs this) (not_le.mpr hy)
      linarith
    · intro hx
      exact csInf_le hbdd hx
  set q : ℝ → ℝ := fun u => if 0 < u ∧ u < 1 then sInf {y | u ≤ F y} else 0 with hq
  have hgal : ∀ u : ℝ, 0 < u → u < 1 → ∀ x : ℝ, (q u ≤ x ↔ u ≤ F x) := by
    intro u hu0 hu1 x
    have : q u = sInf {y | u ≤ F y} := if_pos ⟨hu0, hu1⟩
    rw [this]
    exact hgal0 u hu0 hu1 x
  have hmeas : Measurable q := by
    apply measurable_of_Iic
    intro x
    have hset : q ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (F x)) ∪ ((Ioo 0 1)ᶜ ∩ {_u | (0:ℝ) ≤ x}) := by
      ext u
      by_cases hu : 0 < u ∧ u < 1
      · have h1 := hgal u hu.1 hu.2 x
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ioo, mem_compl_iff,
          mem_setOf_eq]
        tauto
      · have hq0 : q u = 0 := if_neg hu
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ioo, mem_compl_iff,
          mem_setOf_eq, hq0]
        tauto
    rw [hset]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union
      (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  refine ⟨q, hmeas, ?_⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic),
    ← ofReal_cdf μ x]
  have hc0 : 0 ≤ F x := cdf_nonneg μ x
  have hc1 : F x ≤ 1 := cdf_le_one μ x
  apply le_antisymm
  · have hsub : q ⁻¹' Iic x ∩ Icc 0 1 ⊆ Icc 0 (F x) ∪ {1} := by
      rintro u ⟨hu, hu01⟩
      by_cases h1 : u = 1
      · right; exact h1
      · left
        rcases eq_or_lt_of_le hu01.1 with h0 | h0
        · rw [← h0]; exact ⟨le_refl _, hc0⟩
        · have hu1 : u < 1 := lt_of_le_of_ne hu01.2 h1
          exact ⟨h0.le, (hgal u h0 hu1 x).mp hu⟩
    calc volume (q ⁻¹' Iic x ∩ Icc 0 1) ≤ volume (Icc 0 (F x) ∪ {1}) := measure_mono hsub
      _ ≤ volume (Icc 0 (F x)) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = ENNReal.ofReal (F x) := by simp
  · have hsub : Ioo 0 (F x) ⊆ q ⁻¹' Iic x ∩ Icc 0 1 := by
      rintro u ⟨hu0, huc⟩
      have hu1 : u < 1 := lt_of_lt_of_le huc hc1
      exact ⟨(hgal u hu0 hu1 x).mpr huc.le, hu0.le, hu1.le⟩
    calc ENNReal.ofReal (F x) = volume (Ioo 0 (F x)) := by simp
      _ ≤ volume (q ⁻¹' Iic x ∩ Icc 0 1) := measure_mono hsub

end Fab3

open MeasureTheory ProbabilityTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K _
  obtain ⟨φ, hφ⟩ := MeasureTheory.exists_measurableEmbedding_real Y
  set ν : Measure Y := Measure.bind (volume : Measure I) K with hν
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  haveI : IsProbabilityMeasure (ν.map φ) :=
    Measure.isProbabilityMeasure_map hφ.measurable.aemeasurable
  obtain ⟨q, hq, hqμ⟩ := Fab3.exists_quantile (ν.map φ)
  have hg : Measurable (fun u : I => hφ.invFun (q u)) :=
    hφ.measurable_invFun.comp (hq.comp measurable_subtype_coe)
  refine ⟨fun u => hφ.invFun (q u), hg, ?_⟩
  intro e he hbd
  obtain ⟨C, hC⟩ := hbd
  have h1 : (volume : Measure I).map (fun u : I => q u) = ν.map φ := by
    have h2 : (volume : Measure I).map (Subtype.val : I → ℝ) = volume.restrict (Set.Icc (0:ℝ) 1) :=
      unitInterval.measurePreserving_coe.map_eq
    rw [← hqμ, ← h2, Measure.map_map hq measurable_subtype_coe]
    rfl
  have hmap : (volume : Measure I).map (fun u : I => hφ.invFun (q u)) = ν := by
    have h3 : (fun u : I => hφ.invFun (q u)) = hφ.invFun ∘ (fun u : I => q u) := rfl
    have hqm : Measurable (fun u : I => q u) := hq.comp measurable_subtype_coe
    rw [h3, ← Measure.map_map hφ.measurable_invFun hqm, h1,
      Measure.map_map hφ.measurable_invFun hφ.measurable]
    have h4 : hφ.invFun ∘ φ = id := funext hφ.leftInverse_invFun
    rw [h4, Measure.map_id]
  have hint : Integrable e ν :=
    Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  calc (∫ u : I, e (hφ.invFun (q u)))
      = ∫ y, e y ∂((volume : Measure I).map (fun u : I => hφ.invFun (q u))) :=
        (integral_map hg.aemeasurable he.aestronglyMeasurable).symm
    _ = ∫ y, e y ∂ν := by rw [hmap]
    _ = ∫ u : I, ∫ y, e y ∂K u := by
        rw [hν, Measure.comp_eq_comp_const_apply] at hint ⊢
        rw [Kernel.integral_comp hint, Kernel.const_apply]
