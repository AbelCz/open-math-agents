import OMAStatements.S_mo_504132
import Mathlib

open Set Filter Metric
open scoped Topology ENNReal

theorem part1 (X Y ι : Type*) [MetricSpace X] [MetricSpace Y] (l : Filter ι)
      (A : ι → Set X) (S : Set X) (f : X → Y)
      (hS : IsClosed S) (hf : Continuous f)
      (hp : ∀ (z : Y) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (f ⁻¹' Metric.closedEBall z r))
      (hA : ∀ x : X, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S)))
      (y : Y) : Tendsto (fun i => infEDist y (closure (f '' A i))) l
        (𝓝 (infEDist y (closure (f '' S)))) := by
  simp only [Metric.infEDist_closure]
  rw [tendsto_order]
  constructor
  · intro a ha
    by_contra hcon
    have hfr : ∃ᶠ i in l, infEDist y (f '' A i) ≤ a := by
      exact (Filter.not_eventually.mp hcon).mono fun i hi => not_lt.mp hi
    obtain ⟨a', haa', ha'd⟩ := exists_between ha
    have ha'top : a' ≠ ∞ := ne_top_of_lt ha'd
    set T : Set ι := {i | infEDist y (f '' A i) ≤ a} with hT
    have hex : ∀ i ∈ T, ∃ x ∈ A i, edist y (f x) < a' := by
      intro i hi
      have : infEDist y (f '' A i) < a' := lt_of_le_of_lt hi haa'
      obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := (Metric.infEDist_lt_iff).mp this
      exact ⟨x, hx, hw⟩
    obtain ⟨i0, hi0⟩ := hfr.exists
    obtain ⟨x0, -, -⟩ := hex i0 hi0
    haveI : Nonempty X := ⟨x0⟩
    choose! xs hxsA hxsd using hex
    have hne : (l ⊓ 𝓟 T).NeBot := by
      rw [← Filter.frequently_iff_neBot]; exact hfr
    set u : Ultrafilter ι := Ultrafilter.of (l ⊓ 𝓟 T) with hu
    have hul : (u : Filter ι) ≤ l ⊓ 𝓟 T := Ultrafilter.of_le _
    have huT : ∀ᶠ i in (u : Filter ι), i ∈ T := by
      have : (u : Filter ι) ≤ 𝓟 T := hul.trans inf_le_right
      exact Filter.le_principal_iff.mp this
    have hK : ∀ᶠ i in (u : Filter ι), xs i ∈ f ⁻¹' Metric.closedEBall y a' := by
      filter_upwards [huT] with i hi
      have := hxsd i hi
      simp only [mem_preimage, Metric.mem_closedEBall]
      rw [edist_comm]; exact this.le
    obtain ⟨z, hzK, hz⟩ := (hp y a' ha'top).ultrafilter_le_nhds (Ultrafilter.map xs u)
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr hK)
    have h1 : Tendsto (fun i => infEDist z (A i)) (u : Filter ι) (𝓝 0) := by
      have hz' : Tendsto xs (u : Filter ι) (𝓝 z) := by
        exact hz
      have : Tendsto (fun i => edist z (xs i)) (u : Filter ι) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := z)).edist hz'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
        (Filter.Eventually.of_forall fun i => bot_le) ?_
      filter_upwards [huT] with i hi
      exact Metric.infEDist_le_edist_of_mem (hxsA i hi)
    have h2 : Tendsto (fun i => infEDist z (A i)) (u : Filter ι) (𝓝 (infEDist z S)) :=
      (hA z).mono_left (hul.trans inf_le_left)
    have h3 : infEDist z S = 0 := tendsto_nhds_unique h2 h1
    have hzS : z ∈ S := by
      have : z ∈ closure S := Metric.mem_closure_iff_infEDist_zero.mpr h3
      rwa [hS.closure_eq] at this
    have h4 : infEDist y (f '' S) ≤ edist y (f z) := Metric.infEDist_le_edist_of_mem ⟨z, hzS, rfl⟩
    have h5 : edist y (f z) ≤ a' := by
      have := hzK
      simp only [mem_preimage, Metric.mem_closedEBall] at this
      rwa [edist_comm]
    exact absurd (lt_of_le_of_lt (h4.trans h5) ha'd) (lt_irrefl _)
  · intro b hb
    obtain ⟨w, ⟨s, hs, rfl⟩, hw⟩ := (Metric.infEDist_lt_iff).mp hb
    have hc : Continuous fun a => edist y (f a) := continuous_const.edist hf
    obtain ⟨ε, hε, hεs⟩ := EMetric.mem_nhds_iff.mp (hc.continuousAt.eventually (Iio_mem_nhds hw))
    have h0 : infEDist s S < ε := by rw [Metric.infEDist_zero_of_mem hs]; exact hε
    filter_upwards [(hA s).eventually (Iio_mem_nhds h0)] with i hi
    obtain ⟨a, haA, ha⟩ := (Metric.infEDist_lt_iff).mp hi
    have : edist y (f a) < b := hεs (by rw [Metric.mem_eball, edist_comm]; exact ha)
    exact lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem ⟨a, haA, rfl⟩) this

theorem part2 : (∃ (f : ℝ → ℝ) (A : ℕ → Set ℝ) (S : Set ℝ),
      Continuous f ∧ (∀ n, IsClosed (A n)) ∧ IsClosed S ∧
      (∀ x : ℝ, Tendsto (fun n => infEDist x (A n)) atTop (𝓝 (infEDist x S))) ∧
      ¬ ∀ y : ℝ, Tendsto (fun n => infEDist y (closure (f '' A n))) atTop
        (𝓝 (infEDist y (closure (f '' S))))) := by
  refine ⟨Real.arctan, fun n => {(n : ℝ)}, ∅, Real.continuous_arctan, fun n => isClosed_singleton,
    isClosed_empty, ?_, ?_⟩
  · intro x
    simp only [Metric.infEDist_empty, Metric.infEDist_singleton]
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro r
    have h : ∀ᶠ n : ℕ in atTop, x + r < (n : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (x + r)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact lt_of_lt_of_le hN (by exact_mod_cast hn)
    filter_upwards [h] with n hn
    rw [edist_dist, Real.dist_eq]
    have : (r : ℝ) < |x - n| := by
      rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    calc (r : ENNReal) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by linarith [r.2, this])).mpr this
  · intro h
    have h0 := h 0
    simp only [Set.image_empty, closure_empty, Metric.infEDist_empty, Set.image_singleton,
      closure_singleton, Metric.infEDist_singleton] at h0
    have h1 : Tendsto (fun n : ℕ => edist (0:ℝ) (Real.arctan n)) atTop (𝓝 (edist (0:ℝ) (Real.pi / 2))) :=
      (tendsto_const_nhds.edist (((Real.tendsto_arctan_atTop).mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop))
    have := tendsto_nhds_unique h0 h1
    exact absurd this.symm (edist_ne_top _ _)

theorem OMA.solution : type_of% @OMA.S_mo_504132.main :=
  ⟨fun X Y ι _ _ l A S f hS hf hp hA y => part1 X Y ι l A S f hS hf hp hA y, part2⟩
