import OMAStatements.S_mo_64417
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_64417

lemma seg_frontier {X : Type*} [TopologicalSpace X] (S W : Set X) (hS : IsPreconnected S)
    (a b : X) (ha : a ∈ S) (haW : a ∈ W) (hb : b ∈ S) (hbW : b ∉ W) :
    ∃ q ∈ S, q ∈ frontier W := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ interior W ∪ (closure W)ᶜ := by
    intro q hq
    by_cases hc : q ∈ closure W
    · left
      by_contra hi
      exact hcon q hq ⟨hc, hi⟩
    · right; exact hc
  have h1 : (S ∩ interior W).Nonempty := by
    refine ⟨a, ha, ?_⟩
    by_contra hi
    exact hcon a ha ⟨subset_closure haW, hi⟩
  have h2 : (S ∩ (closure W)ᶜ).Nonempty := by
    refine ⟨b, hb, ?_⟩
    intro hc
    exact hcon b hb ⟨hc, fun hi => hbW (interior_subset hi)⟩
  obtain ⟨q, _, hq1, hq2⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hsub h1 h2
  exact hq2 (subset_closure (interior_subset hq1))

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A lam ⟨x, hx0, hx⟩
  have hsub : numericalRange A ⊆ Metric.closedBall (0 : ℂ) ‖A‖ := by
    rintro z ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc ‖⟪y, A y⟫_ℂ‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := by gcongr; exact A.le_opNorm y
      _ = ‖A‖ := by rw [hy]; ring
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hlam : lam ∈ numericalRange A := by
    have hy : ‖(‖x‖⁻¹ : ℂ) • x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hxn]
    refine ⟨(‖x‖⁻¹ : ℂ) • x, hy, ?_⟩
    have hA : A ((‖x‖⁻¹ : ℂ) • x) = lam • ((‖x‖⁻¹ : ℂ) • x) := by
      rw [map_smul, hx, smul_comm]
    rw [hA, inner_smul_right, inner_self_eq_norm_sq_to_K, hy]
    simp
  have hle : ‖lam‖ ≤ ‖A‖ := by simpa using hsub hlam
  obtain ⟨u, hu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖lam‖ * u = lam := by
    by_cases h0 : lam = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : ‖lam‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have hn' : (‖lam‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      refine ⟨lam / ‖lam‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self hn]
      · field_simp
  set p : ℂ := lam + ((‖A‖ - ‖lam‖ : ℝ) : ℂ) * u with hp
  have hpn : ‖p‖ = ‖A‖ := by
    have : p = ((‖A‖ : ℝ) : ℂ) * u := by
      rw [hp]; push_cast; linear_combination -hu.2
    rw [this, norm_mul, Complex.norm_real, norm_norm, hu.1, mul_one]
  have hd : dist lam p = ‖A‖ - ‖lam‖ := by
    rw [dist_eq_norm, hp]
    have : lam - (lam + ((‖A‖ - ‖lam‖ : ℝ) : ℂ) * u) = -(((‖A‖ - ‖lam‖ : ℝ) : ℂ) * u) := by ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, hu.1, mul_one, Real.norm_of_nonneg (by linarith)]
  by_cases hpW : p ∈ numericalRange A
  · have hf : p ∈ frontier (numericalRange A) := by
      refine ⟨subset_closure hpW, fun hi => ?_⟩
      have := interior_mono hsub hi
      rw [interior_closedBall', mem_ball_zero_iff] at this
      linarith
    exact (Metric.infDist_le_dist_of_mem hf).trans hd.le
  · obtain ⟨q, hq, hqf⟩ := seg_frontier (segment ℝ lam p) (numericalRange A)
      (convex_segment lam p).isPreconnected lam p (left_mem_segment ℝ lam p) hlam
      (right_mem_segment ℝ lam p) hpW
    refine (Metric.infDist_le_dist_of_mem hqf).trans ?_
    have h3 := dist_add_dist_of_mem_segment hq
    have h4 : 0 ≤ dist q p := dist_nonneg
    linarith
