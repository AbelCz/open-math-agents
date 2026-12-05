import OMAStatements.S_mo_85904
import Mathlib

open OMA.S_mo_85904 Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro H
  obtain ⟨s, y, hs, h0s, hy0, hv0, hsol⟩ := H 1 (by norm_num) le_rfl (fun _ => -1) id
    ⟨0, LipschitzWith.const _⟩ ⟨1, LipschitzWith.id⟩ 0 0 0
  have hD : ∀ t ∈ s, DifferentiableAt ℝ y t := fun t ht => (hsol t ht).1
  have hV : ∀ t ∈ s, HasDerivAt (deriv y) (-1 * heaviside 1 (y t)) t := by
    intro t ht
    simpa using (hsol t ht).2
  have hsn : s ∈ 𝓝 (0:ℝ) := hs.mem_nhds h0s
  have hder0 : HasDerivAt (deriv y) (-1) 0 := by
    have := hV 0 h0s
    simpa [hy0, heaviside] using this
  -- v < 0 right of 0
  have hslope := hder0.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (deriv y (0 + t) - deriv y 0) < -1/2 := 
    hslope.eventually (gt_mem_nhds (by norm_num))
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), deriv y t < 0 := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0:ℝ) < t := ht0
    simp only [zero_add, hv0, sub_zero, smul_eq_mul] at ht
    by_contra hc
    push Not at hc
    have : 0 ≤ t⁻¹ * deriv y t := mul_nonneg (inv_nonneg.mpr ht0'.le) hc
    linarith
  obtain ⟨u, hu, hus⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hneg
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hsn
  set w := min u ε with hw
  have hw0 : 0 < w := lt_min (by simpa using hu) hε
  have hwu : w ≤ u := min_le_left _ _
  have hwε : w ≤ ε := min_le_right _ _
  have hIs : ∀ t ∈ Ioo (0:ℝ) w, t ∈ s := by
    intro t ht
    apply hεs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2]
  have hneg2 : ∀ t ∈ Ioo (0:ℝ) w, deriv y t < 0 := by
    intro t ht
    exact hus ⟨ht.1, lt_of_lt_of_le ht.2 hwu⟩
  have hs0 : ∀ t ∈ Ioo (0:ℝ) w, y t < 0 := by
    intro t ht
    have hcont : ContinuousOn y (Icc 0 t) := by
      intro x hx
      refine (hD x ?_).continuousAt.continuousWithinAt
      rcases eq_or_lt_of_le hx.1 with h | h
      · rw [← h]; exact h0s
      · exact hIs x ⟨h, lt_of_le_of_lt hx.2 ht.2⟩
    have hanti : StrictAntiOn y (Icc 0 t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont
      intro x hx
      rw [interior_Icc] at hx
      exact hneg2 x ⟨hx.1, lt_trans hx.2 ht.2⟩
    have := hanti (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht.1.le⟩)
      (show t ∈ Icc 0 t from ⟨ht.1.le, le_rfl⟩) ht.1
    rwa [hy0] at this
  have hder : ∀ t ∈ Ioo (0:ℝ) w, HasDerivAt (deriv y) 0 t := by
    intro t ht
    have := hV t (hIs t ht)
    have h2 : heaviside 1 (y t) = 0 := by simp [heaviside, hs0 t ht]
    simpa [h2] using this
  have hconst : ∀ t ∈ Ioo (0:ℝ) w, deriv y t = deriv y (w/2) := by
    intro t ht
    refine IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo ?_ ?_ ht
      (show w/2 ∈ Ioo (0:ℝ) w from ⟨by linarith, by linarith⟩)
    · exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      exact (hder x hx).deriv
  have hlim1 : Tendsto (deriv y) (𝓝[>] (0:ℝ)) (𝓝 (deriv y 0)) :=
    hder0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (deriv y) (𝓝[>] (0:ℝ)) (𝓝 (deriv y (w/2))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hw0] with t ht
    exact (hconst t ht).symm
  have := tendsto_nhds_unique hlim1 hlim2
  have hh := hneg2 (w/2) ⟨by linarith, by linarith⟩
  rw [← this, hv0] at hh
  exact lt_irrefl _ hh
