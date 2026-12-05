import OMAStatements.S_mo_332926
import Mathlib

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace Son18

variable {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K]

lemma rn_atom (μ ρ : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (hac : μ ≪ ρ) (x : K)
    (hx : 0 < ρ {x}) : μ.rnDeriv ρ x = μ {x} / ρ {x} := by
  have h := Measure.setLIntegral_rnDeriv hac {x}
  rw [lintegral_singleton] at h
  rw [ENNReal.eq_div_iff hx.ne' (measure_ne_top _ _), mul_comm]
  exact h

lemma ac_of_atoms (μ ρ : Measure K) (S : Finset K) (hμ : μ (↑S : Set K)ᶜ = 0)
    (hρ : ∀ x ∈ S, 0 < ρ {x}) : μ ≪ ρ := by
  intro A hA
  have hsub : A ⊆ (↑S : Set K)ᶜ := by
    intro y hy hyS
    have := hρ y (by exact_mod_cast hyS)
    have h2 : ρ {y} ≤ ρ A := measure_mono (by simpa using hy)
    rw [hA] at h2
    exact absurd this (not_lt.mpr h2)
  exact le_antisymm ((measure_mono hsub).trans hμ.le) bot_le

lemma kl_formula (μ ρ : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (S : Finset K) (hμ : μ (↑S : Set K)ᶜ = 0) (hρ : ∀ x ∈ S, 0 < ρ {x}) :
    klDiv μ ρ = ENNReal.ofReal (∑ x ∈ S, (μ {x}).toReal *
      Real.log ((μ {x}).toReal / (ρ {x}).toReal)) := by
  have hac := ac_of_atoms μ ρ S hμ hρ
  have hae : (↑S : Set K) ∈ ae μ := mem_ae_iff.mpr hμ
  have hres : μ.restrict (↑S : Set K) = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hU : (⋃ i ∈ S, ({i} : Set K)) = ↑S := by ext; simp
  have hval : ∀ x ∈ S, llr μ ρ x = Real.log ((μ {x}).toReal / (ρ {x}).toReal) := by
    intro x hx
    simp only [llr]
    rw [rn_atom μ ρ hac x (hρ x hx), ENNReal.toReal_div]
  have hint : Integrable (llr μ ρ) μ := by
    have : IntegrableOn (llr μ ρ) (↑S : Set K) μ := by
      rw [← hU, integrableOn_finset_iUnion]
      intro i _
      exact integrableOn_singleton enorm_ne_top (measure_lt_top _ _)
    rwa [IntegrableOn, hres] at this
  rw [klDiv_of_ac_of_integrable hac hint]
  congr 1
  have h1 : ∫ x, llr μ ρ x ∂μ = ∑ x ∈ S, (μ {x}).toReal * Real.log ((μ {x}).toReal / (ρ {x}).toReal) := by
    have e0 : ∫ x, llr μ ρ x ∂μ = ∫ x in (↑S : Set K), llr μ ρ x ∂μ := by
      rw [hres]
    rw [e0, ← hU, integral_biUnion_finset S (fun i _ => measurableSet_singleton i)
      (fun i _ j _ hij => Set.disjoint_singleton.mpr hij)
      (fun i _ => integrableOn_singleton enorm_ne_top (measure_lt_top _ _))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_singleton, smul_eq_mul, hval i hi]
    rfl
  rw [h1]
  simp

end Son18

theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hμ hS νs hνs
  have hat : ∀ x ∈ S, Tendsto (fun n => ((νs n : Measure K) {x}).toReal) atTop
      (𝓝 ((ν : Measure K) {x}).toReal) := by
    intro x hx
    have hfr : (ν : Measure K) (frontier {x}) = 0 := by
      have : frontier ({x} : Set K) = ∅ := by
        rw [frontier, (hS x hx).1.interior_eq, isClosed_singleton.closure_eq]; simp
      rw [this]; simp
    have := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hνs hfr
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hposE : ∀ x ∈ S, 0 < (ν : Measure K) {x} := by
    intro x hx
    have := ENNReal.coe_pos.mpr (hS x hx).2
    rwa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at this
  have hposr : ∀ x ∈ S, 0 < ((ν : Measure K) {x}).toReal := fun x hx =>
    ENNReal.toReal_pos (hposE x hx).ne' (measure_ne_top _ _)
  have hev : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < (νs n : Measure K) {x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    filter_upwards [(hat x hx).eventually (lt_mem_nhds (hposr x hx))] with n hn
    exact (ENNReal.toReal_pos_iff.mp hn).1
  have hF : Tendsto (fun n => ∑ x ∈ S, ((μ : Measure K) {x}).toReal *
        Real.log (((μ : Measure K) {x}).toReal / ((νs n : Measure K) {x}).toReal)) atTop
      (𝓝 (∑ x ∈ S, ((μ : Measure K) {x}).toReal *
        Real.log (((μ : Measure K) {x}).toReal / ((ν : Measure K) {x}).toReal))) := by
    refine tendsto_finsetSum _ fun x hx => ?_
    by_cases ha : ((μ : Measure K) {x}).toReal = 0
    · simp [ha]
    · have h1 := (hat x hx)
      have h2 : Tendsto (fun n => ((μ : Measure K) {x}).toReal / ((νs n : Measure K) {x}).toReal)
          atTop (𝓝 (((μ : Measure K) {x}).toReal / ((ν : Measure K) {x}).toReal)) :=
        tendsto_const_nhds.div h1 (hposr x hx).ne'
      have hne : ((μ : Measure K) {x}).toReal / ((ν : Measure K) {x}).toReal ≠ 0 :=
        div_ne_zero ha (hposr x hx).ne'
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hne).tendsto.comp h2)
  have hνpos : ∀ x ∈ S, 0 < (ν : Measure K) {x} := hposE
  rw [Son18.kl_formula (μ : Measure K) (ν : Measure K) S hμ hνpos]
  refine (ENNReal.tendsto_ofReal hF).congr' ?_
  filter_upwards [hev] with n hn
  rw [Son18.kl_formula (μ : Measure K) (νs n : Measure K) S hμ hn]
