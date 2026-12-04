import OMAStatements.S_arxiv_2111_11970
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2111_11970 in
open Set Filter MeasureTheory in
open scoped ENNReal symmDiff Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  set v₀ : V := ((‖x‖ : ℝ) : ℂ)⁻¹ • x with hv₀
  have hn : ‖v₀‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  have hFm : ∀ n, MeasurableSet (F n) := fun n => (hopen n).measurableSet
  -- positivity of the denominator
  have hδ : 0 < mass μ π v₀ v₀ (F 0) := by
    have hdc : Continuous (density π v₀ v₀) := by
      unfold density
      exact ENNReal.continuous_ofReal.comp
        (((hcont v₀).inner continuous_const).norm.pow 2)
    have hd1 : density π v₀ v₀ 1 = 1 := by
      unfold density
      simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, inner_self_eq_norm_sq_to_K, hn]
      simp
    set U : Set G := F 0 ∩ {g | (1/2 : ℝ≥0∞) < density π v₀ v₀ g} with hU
    have hUo : IsOpen U := (hopen 0).inter (isOpen_lt continuous_const hdc)
    have hU1 : (1 : G) ∈ U := ⟨hone, by
      show (1/2 : ℝ≥0∞) < density π v₀ v₀ 1
      rw [hd1]; exact ENNReal.half_lt_self (by simp) (by simp)⟩
    have hUpos : 0 < μ U := hUo.measure_pos μ ⟨1, hU1⟩
    have h1 : mass μ π v₀ v₀ U ≥ (1/2 : ℝ≥0∞) * μ U := by
      unfold mass
      rw [withDensity_apply _ hUo.measurableSet, ← setLIntegral_const]
      exact setLIntegral_mono' hUo.measurableSet (fun g hg => le_of_lt hg.2)
    have h2 : mass μ π v₀ v₀ U ≤ mass μ π v₀ v₀ (F 0) := measure_mono (fun g hg => hg.1)
    have h3 : 0 < (1/2 : ℝ≥0∞) * μ U := by
      apply ENNReal.mul_pos (by simp) hUpos.ne'
    exact lt_of_lt_of_le h3 (h1.trans h2)
  have hden : ∀ n, mass μ π v₀ v₀ (F 0) ≤ mass μ π v₀ v₀ (F n) :=
    fun n => measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hn, ?_, ?_⟩
  · intro v w
    refine ⟨mass μ π v w univ / mass μ π v₀ v₀ (F 0), ?_, ?_⟩
    · exact ENNReal.div_ne_top (hsq v w) hδ.ne'
    · intro n
      exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hden n)
  · intro v w K hK ε hε
    set η := ε * mass μ π v₀ v₀ (F 0) with hη
    have hηpos : 0 < η := ENNReal.mul_pos hε.ne' hδ.ne'
    -- tail tends to zero
    have hfin : IsFiniteMeasure (mass μ π v w) := ⟨by simpa using lt_top_iff_ne_top.2 (hsq v w)⟩
    have htail : Tendsto (fun m => mass μ π v w (F m)ᶜ) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := mass μ π v w) (s := fun m => (F m)ᶜ)
        (fun m => (hFm m).compl.nullMeasurableSet)
        (fun a b hab => compl_subset_compl.2 (hmono hab)) ⟨0, measure_ne_top _ _⟩
      rwa [← compl_iUnion, hcover, compl_univ, measure_empty] at this
    obtain ⟨m, hm⟩ := (htail.eventually (gt_mem_nhds hηpos)).exists
    -- compactness
    have hQ : IsCompact ((fun t : G × G × G => t.2.1 * t.2.2 * t.1⁻¹) ''
        (K ×ˢ K ×ˢ closure (F m))) := by
      apply IsCompact.image
      · exact hK.prod (hK.prod (hcompact m))
      · fun_prop
    obtain ⟨N, hN⟩ := hQ.elim_directed_cover F hopen (by rw [hcover]; exact subset_univ _)
      hmono.directed_le
    rw [eventually_atTop]
    refine ⟨max N m, fun n hn' a ha b hb => ?_⟩
    have hsub : F n ∆ shifted (F n) a b ⊆ (F m)ᶜ := by
      intro g hg
      intro hgm
      rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply h2
        have : b * g * a⁻¹ ∈ F N := hN ⟨(a, b, g), ⟨ha, hb, subset_closure hgm⟩, rfl⟩
        exact hmono (le_trans (le_max_left _ _) hn') this
      · exact h2 (hmono (le_trans (le_max_right _ _) hn') hgm)
    calc mass μ π v w (F n ∆ shifted (F n) a b) / mass μ π v₀ v₀ (F n)
        ≤ mass μ π v w (F n ∆ shifted (F n) a b) / mass μ π v₀ v₀ (F 0) :=
          ENNReal.div_le_div le_rfl (hden n)
      _ ≤ ε := by
          have hδt : mass μ π v₀ v₀ (F 0) ≠ ∞ := ne_top_of_le_ne_top (hsq v₀ v₀) (measure_mono (subset_univ _))
          rw [ENNReal.div_le_iff hδ.ne' hδt]
          exact (measure_mono hsub).trans hm.le
