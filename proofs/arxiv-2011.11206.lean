import OMAStatements.S_arxiv_2011_11206

open Filter Set Topology OMA.S_arxiv_2011_11206

lemma son69_crit_dilate (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ) (hdiff : Differentiable ℝ f)
    (hscale : ∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z) (t : ℝ) (ht : 0 < t)
    (z : ℂ × ℂ) (hz : Critical f z) : Critical f (dilate p t z) := by
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((t ^ p.1) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((t ^ p.2) • ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hL : ∀ w, L w = dilate p t w := by intro w; simp [L, dilate]
  have hcomp : (f ∘ L) = fun w => t ^ d • f w := by
    funext w; simp only [Function.comp, hL]; exact hscale t ht w
  have h1 : HasFDerivAt (f ∘ L) ((fderiv ℝ f (L z)).comp L) z :=
    (hdiff (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have h2 : HasFDerivAt (fun w => t ^ d • f w) ((t ^ d) • fderiv ℝ f z) z :=
    ((hdiff z).hasFDerivAt).const_smul (t ^ d)
  rw [hcomp] at h1
  have h3 := h1.unique h2
  intro hsurj
  apply hz
  rw [hL] at h3
  intro w
  have hLs : Function.Surjective L := by
    intro v
    refine ⟨((t ^ p.1)⁻¹ • v.1, (t ^ p.2)⁻¹ • v.2), ?_⟩
    have h1 : t ^ p.1 ≠ 0 := (pow_pos ht _).ne'
    have h2 : t ^ p.2 ≠ 0 := (pow_pos ht _).ne'
    have h1' : ((t : ℂ) ^ p.1) ≠ 0 := by exact_mod_cast h1
    have h2' : ((t : ℂ) ^ p.2) ≠ 0 := by exact_mod_cast h2
    ext <;> simp [L, h1', h2']
  have hs2 : Function.Surjective ((fderiv ℝ f (dilate p t z)).comp L) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (by rw [← hL] at hsurj; exact hsurj : Function.Surjective (fderiv ℝ f (L z))).comp hLs
  rw [h3] at hs2
  obtain ⟨x, hx⟩ := hs2 w
  refine ⟨t ^ d • x, ?_⟩
  rw [map_smul]
  exact hx

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206.main := by
  intro f p d hdiff hp1 hp2 hscale
  refine ⟨fun hgood q hq1 hq2 γ a b hγ hγ0 hcrit ha hb => ?_, fun h => h p hp1 hp2⟩
  by_contra hab
  push Not at hab
  obtain ⟨hna, hnb⟩ := hab
  have e1 := ha.eventually_ne hna
  have e2 := hb.eventually_ne hnb
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t0, ht1, ht2, ht3, ht4⟩ := (e1.and (e2.and (hcrit.and hpos))).exists
  have hx : (γ t0).1 ≠ 0 := by
    intro h; apply ht1; rw [h]; simp
  have hy : (γ t0).2 ≠ 0 := by
    intro h; apply ht2; rw [h]; simp
  have ht0 : (0 : ℝ) < t0 := ht4
  have := hgood (fun s => dilate p s (γ t0)) (γ t0).1 (γ t0).2 ?_ ?_ ?_ ?_ ?_
  · rcases this with h | h
    · exact hx h
    · exact hy h
  · unfold dilate
    apply AnalyticAt.prod
    · exact (analyticAt_id.pow _).smul analyticAt_const
    · exact (analyticAt_id.pow _).smul analyticAt_const
  · simp [dilate, zero_pow hp1.ne', zero_pow hp2.ne']
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with s hs
    exact son69_crit_dilate f p d hdiff hscale s hs _ ht3
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with s hs
    have : s ^ p.1 ≠ 0 := (pow_pos hs _).ne'
    simp only [dilate, smul_smul, inv_mul_cancel₀ this, one_smul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with s hs
    have : s ^ p.2 ≠ 0 := (pow_pos hs _).ne'
    simp only [dilate, smul_smul, inv_mul_cancel₀ this, one_smul]
