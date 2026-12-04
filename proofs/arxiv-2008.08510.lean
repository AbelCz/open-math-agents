import OMAStatements.S_arxiv_2008_08510

-- Problem: Invariant states of hydrodynamic limits of randomized load balancing networks
-- Upstream: formal-conjectures statements/arxiv-2008.08510.lean:0 (declaration OMA.S_arxiv_2008_08510.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Filter Topology in
lemma OMA.fab_key (b : ℝ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Ioo 0 b))
    (hder : ∀ x ∈ Set.Ioo 0 b, f x = 0 → deriv f x < 0)
    (x1 x2 : ℝ) (h1 : x1 ∈ Set.Ioo 0 b) (h2 : x2 ∈ Set.Ioo 0 b) (f1 : f x1 = 0) (f2 : f x2 = 0)
    (hlt : x1 < x2) : False := by
  have hcont : ContinuousOn f (Ioo 0 b) := hf.continuousOn
  have hdiff : ∀ x ∈ Ioo 0 b, HasDerivAt f (deriv f x) x := fun x hx =>
    ((hf.differentiableOn_one x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hslope : ∀ x ∈ Ioo 0 b, f x = 0 → ∀ᶠ y in 𝓝[≠] x, f y / (y - x) < 0 := by
    intro x hx hfx
    have hs := hasDerivAt_iff_tendsto_slope.mp (hdiff x hx)
    have hneg := hs.eventually (eventually_lt_nhds (hder x hx hfx))
    filter_upwards [hneg] with y hy
    rw [slope_def_field, hfx, sub_zero] at hy
    exact hy
  have hR : ∀ᶠ y in 𝓝[>] x1, f y < 0 := by
    have := (hslope x1 h1 f1).filter_mono (nhdsGT_le_nhdsNE x1)
    filter_upwards [this, self_mem_nhdsWithin] with y hy hy'
    have hpos : 0 < y - x1 := sub_pos.mpr hy'
    by_contra hc
    exact absurd hy (not_lt.mpr (div_nonneg (not_lt.mp hc) hpos.le))
  obtain ⟨u, hu, hsubu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hR
  have hu' : x1 < u := hu
  have hux2 : u ≤ x2 := by
    by_contra hc
    have : f x2 < 0 := hsubu ⟨hlt, not_le.mp hc⟩
    linarith
  have hIcc : Icc u x2 ⊆ Ioo 0 b := fun y hy => ⟨by linarith [h1.1, hy.1], by linarith [h2.2, hy.2]⟩
  have hclosed : IsClosed (Icc u x2 ∩ f ⁻¹' {0}) :=
    (hcont.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcomp : IsCompact (Icc u x2 ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨s, ⟨hs1, hs2⟩, hsmin⟩ := hcomp.exists_isLeast ⟨x2, ⟨hux2, le_refl _⟩, f2⟩
  have hfs : f s = 0 := hs2
  have hsb : s ∈ Ioo 0 b := hIcc hs1
  have hx1s : x1 < s := lt_of_lt_of_le hu' hs1.1
  have hneg : ∀ y ∈ Ioo x1 s, f y < 0 := by
    intro y hy
    by_contra hc
    have hc' : 0 ≤ f y := not_lt.mp hc
    have huy : u ≤ y := by
      by_contra h
      exact hc (hsubu ⟨hy.1, not_le.mp h⟩)
    have hw : f ((x1 + u) / 2) < 0 := hsubu ⟨by linarith, by linarith⟩
    have hwy : (x1 + u) / 2 ≤ y := by linarith
    have hsub2 : Icc ((x1 + u) / 2) y ⊆ Ioo 0 b := fun z hz =>
      ⟨by linarith [h1.1, hz.1], by linarith [hsb.2, hz.2, hy.2]⟩
    have hivt := intermediate_value_Icc hwy (hcont.mono hsub2)
    obtain ⟨c, hc1, hc2⟩ := hivt ⟨hw.le, hc'⟩
    have hcu : u ≤ c := by
      by_contra h
      have : f c < 0 := hsubu ⟨by linarith [hc1.1], not_le.mp h⟩
      linarith
    have : s ≤ c := hsmin ⟨⟨hcu, by linarith [hc1.2, hy.2, hs1.2]⟩, hc2⟩
    linarith [hc1.2, hy.2]
  have hL : ∀ᶠ y in 𝓝[<] s, 0 < f y := by
    have := (hslope s hsb hfs).filter_mono (nhdsLT_le_nhdsNE s)
    filter_upwards [this, self_mem_nhdsWithin] with y hy hy'
    have hneg' : y - s < 0 := sub_neg.mpr hy'
    by_contra hc
    exact absurd hy (not_lt.mpr (div_nonneg_of_nonpos (not_lt.mp hc) hneg'.le))
  have hI : ∀ᶠ y in 𝓝[<] s, y ∈ Ioo x1 s := Ioo_mem_nhdsLT hx1s
  obtain ⟨y, hy1, hy2⟩ := (hL.and hI).exists
  linarith [hneg y hy2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf h0 hb ⟨x0, hx0, hfx0⟩ hder
  refine ⟨x0, ⟨hx0, hfx0⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact OMA.fab_key b f hf hder y x0 hy hx0 hfy hfx0 h
  · exact OMA.fab_key b f hf hder x0 y hx0 hy hfx0 hfy h
