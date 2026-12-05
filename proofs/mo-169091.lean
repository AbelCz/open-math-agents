import OMAStatements.S_mo_169091
import Mathlib

open scoped Pointwise
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hinj hC hcone hint
  classical
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  rw [← closure_subset_iff_isClosed]
  intro p hp
  obtain ⟨u, hu, hup⟩ := mem_closure_iff_ultrafilter.mp hp
  have hdec : ∀ q ∈ C + Set.range T, ∃ c ∈ C, ∃ v : V, q = c + T v := by
    intro q hq
    obtain ⟨c, hc, _, ⟨v, rfl⟩, h⟩ := Set.mem_add.mp hq
    exact ⟨c, hc, v, h.symm⟩
  choose! cf hcf vf hvf using hdec
  have hpu : Tendsto (fun q : WeakDual ℝ X => q) (u : Filter (WeakDual ℝ X)) (𝓝 p) := hup
  by_cases hb : ∃ M : ℝ, ∀ᶠ q in (u : Filter (WeakDual ℝ X)), ‖vf q‖ ≤ M
  · obtain ⟨M, hM⟩ := hb
    have hK : IsCompact (Metric.closedBall (0 : V) M) := isCompact_closedBall _ _
    have hmap : (↑(u.map vf) : Filter V) ≤ 𝓟 (Metric.closedBall (0 : V) M) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact hM.mono fun q hq => by simpa using hq
    obtain ⟨v0, -, hv0⟩ := hK.ultrafilter_le_nhds (u.map vf) hmap
    have hv : Tendsto vf (u : Filter (WeakDual ℝ X)) (𝓝 v0) := by
      rw [Tendsto, ← Ultrafilter.coe_map]; exact hv0
    have htT : Tendsto (fun q => T (vf q)) (u : Filter (WeakDual ℝ X)) (𝓝 (T v0)) :=
      (T.continuous.tendsto v0).comp hv
    have hq : Tendsto (fun q : WeakDual ℝ X => q - T (vf q)) (u : Filter (WeakDual ℝ X))
        (𝓝 (p - T v0)) := hpu.sub htT
    have hmem : ∀ᶠ q in (u : Filter (WeakDual ℝ X)), q - T (vf q) ∈ C := by
      filter_upwards [hu] with q hq
      have := hvf q hq
      have h2 : q - T (vf q) = cf q := sub_eq_iff_eq_add.mpr this
      rw [h2]; exact hcf q hq
    have hmemC := hC.mem_of_tendsto hq hmem
    exact Set.mem_add.mpr ⟨p - T v0, hmemC, T v0, ⟨v0, rfl⟩, by abel⟩
  · exfalso
    have hlarge : ∀ M : ℝ, ∀ᶠ q in (u : Filter (WeakDual ℝ X)), M < ‖vf q‖ := by
      intro M
      have := (u.eventually_not (p := fun q => ‖vf q‖ ≤ M)).mpr (fun h => hb ⟨M, h⟩)
      exact this.mono fun q hq => not_le.mp hq
    have hnorm : Tendsto (fun q => ‖vf q‖) (u : Filter (WeakDual ℝ X)) atTop :=
      tendsto_atTop.mpr fun M => (hlarge M).mono fun _ h => h.le
    have hinv : Tendsto (fun q => (‖vf q‖)⁻¹) (u : Filter (WeakDual ℝ X)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnorm
    have hz : Tendsto (fun q : WeakDual ℝ X => (‖vf q‖)⁻¹ • q) (u : Filter (WeakDual ℝ X)) (𝓝 0) := by
      have := hinv.smul hpu
      rwa [zero_smul] at this
    have hpos : ∀ᶠ q in (u : Filter (WeakDual ℝ X)), 0 < ‖vf q‖ := hlarge 0
    have hsph : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere _ _
    have hmap : (↑(u.map fun q => (‖vf q‖)⁻¹ • vf q) : Filter V) ≤ 𝓟 (Metric.sphere (0 : V) 1) := by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [hpos] with q hq
      simp [norm_smul, inv_mul_cancel₀ hq.ne']
    obtain ⟨v1, hv1s, hv1⟩ := hsph.ultrafilter_le_nhds (u.map fun q => (‖vf q‖)⁻¹ • vf q) hmap
    have hw : Tendsto (fun q => (‖vf q‖)⁻¹ • vf q) (u : Filter (WeakDual ℝ X)) (𝓝 v1) := by
      rw [Tendsto, ← Ultrafilter.coe_map]; exact hv1
    have htw : Tendsto (fun q => T ((‖vf q‖)⁻¹ • vf q)) (u : Filter (WeakDual ℝ X)) (𝓝 (T v1)) :=
      (T.continuous.tendsto v1).comp hw
    have hlim : Tendsto (fun q : WeakDual ℝ X => (‖vf q‖)⁻¹ • q - T ((‖vf q‖)⁻¹ • vf q))
        (u : Filter (WeakDual ℝ X)) (𝓝 (0 - T v1)) := hz.sub htw
    have hmem : ∀ᶠ q in (u : Filter (WeakDual ℝ X)),
        (‖vf q‖)⁻¹ • q - T ((‖vf q‖)⁻¹ • vf q) ∈ C := by
      filter_upwards [hu, hpos] with q hq hq0
      have e := congrArg (fun z => (‖vf q‖)⁻¹ • z) (hvf q hq)
      simp only [smul_add] at e
      have h2 : (‖vf q‖)⁻¹ • q - T ((‖vf q‖)⁻¹ • vf q) = (‖vf q‖)⁻¹ • cf q := by
        rw [e, map_smul]
        abel
      rw [h2]
      exact hcone _ (inv_pos.mpr hq0) _ (hcf q hq)
    have hmemC := hC.mem_of_tendsto hlim hmem
    have h0 := hint _ hmemC ⟨-v1, by simp⟩
    rw [zero_sub, neg_eq_zero] at h0
    have : v1 = 0 := hinj (by rw [h0, map_zero])
    rw [this] at hv1s
    simp at hv1s
