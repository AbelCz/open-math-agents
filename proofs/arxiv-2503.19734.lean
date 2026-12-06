import OMAStatements.S_arxiv_2503_19734

-- Problem: Spectral Shift Functions of Lamé Operators
-- Upstream: formal-conjectures statements/arxiv-2503.19734.lean:0 (declaration OMA.S_arxiv_2503_19734.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2503_19734 MeasureTheory Metric Set ENNReal Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  haveI : NeZero k := ⟨hk.ne'⟩
  haveI : Nontrivial (Space k) := by unfold Space; infer_instance
  have hdim : Module.finrank ℝ (Space k) = k := by simp
  refine ⟨?_, ?_⟩
  · intro A hA
    unfold surface
    rw [Measure.toSphere_apply' _ hA, hdim]
  · have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space k))
    rw [hdim] at hmp
    have hg : Measurable (fun p : Metric.sphere (0 : Space k) 1 × Ioi (0 : ℝ) =>
        f ((p.2 : ℝ) • (p.1 : Space k))) :=
      hf.comp ((measurable_snd.subtype_val).smul (measurable_fst.subtype_val))
    have h1 := hmp.lintegral_comp hg
    have h2 : ∫⁻ x : ({0}ᶜ : Set (Space k)), (fun p : Metric.sphere (0 : Space k) 1 × Ioi (0 : ℝ) =>
        f ((p.2 : ℝ) • (p.1 : Space k))) (homeomorphUnitSphereProd (Space k) x)
          ∂((volume : Measure (Space k)).comap (↑)) = ∫⁻ x, f x := by
      have : ∀ x : ({0}ᶜ : Set (Space k)), (fun p : Metric.sphere (0 : Space k) 1 × Ioi (0 : ℝ) =>
          f ((p.2 : ℝ) • (p.1 : Space k))) (homeomorphUnitSphereProd (Space k) x) = f x.1 := by
        intro x
        have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
        simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
      simp only [this]
      rw [lintegral_subtype_comap (measurableSet_singleton 0).compl, restrict_compl_singleton]
    rw [h2] at h1
    rw [h1, lintegral_prod_symm _ hg.aemeasurable]
    unfold Measure.volumeIoiPow
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
    · have := lintegral_subtype_comap (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ)))
        (fun r : ℝ => ENNReal.ofReal (r ^ (k - 1)) * ∫⁻ u : Metric.sphere (0 : Space k) 1, f (r • (u : Space k)) ∂surface k)
      exact this
    · exact hg.lintegral_prod_left'


