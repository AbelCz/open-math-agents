import OMAStatements.S_arxiv_2412_13430

-- Problem: Asymptotic limit of fully coupled multi-scale non-linear stochastic system: the non-autonomous approximation method
-- Upstream: formal-conjectures statements/arxiv-2412.13430.lean:0 (declaration OMA.S_arxiv_2412_13430.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2412_13430 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hf μ ν hμ hν
  have hnn : 0 ≤ sSup (derivativeNorms D) := by
    refine le_trans (abs_nonneg (D μ 0)) (le_csSup hbdd ⟨μ, hμ, 0, rfl⟩)
  have hmix : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → HasSecondMoment (mix t μ ν) := by
    intro t ht
    refine ⟨⟨?_⟩, ?_⟩
    · have h1 : (mix t μ ν) Set.univ = ENNReal.ofReal t * μ Set.univ + ENNReal.ofReal (1 - t) * ν Set.univ := by
        simp [mix]
      rw [h1, hμ.1.measure_univ, hν.1.measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
      simp
    · have h2 : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(mix t μ ν) =
          ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ +
            ENNReal.ofReal (1 - t) * ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν := by
        simp only [mix]
        rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
          MeasureTheory.lintegral_smul_measure]
        simp
      rw [h2]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩
  have hB : ‖(ContinuousLinearMap.mul ℝ ℝ)‖ ≤ 1 := by
    simpa using (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ) : _)
  have hσ : IsFiniteMeasure (signedDiff μ ν hμ hν).variation := by
    rw [← MeasureTheory.SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hpt : ∀ t ∈ Set.Ioc (0:ℝ) 1,
      ‖signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν))‖ ≤
        sSup (derivativeNorms D) * (signedDiff μ ν hμ hν).totalVariation.real Set.univ := by
    intro t ht
    have hm := hmix t ⟨ht.1.le, ht.2⟩
    have hb : ∀ x, ‖D (mix t μ ν) x‖ ≤ sSup (derivativeNorms D) := by
      intro x
      rw [Real.norm_eq_abs]
      exact le_csSup hbdd ⟨_, hm, x, rfl⟩
    have := MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const
      (μ := signedDiff μ ν hμ hν) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := D (mix t μ ν)) (C := sSup (derivativeNorms D)) (Filter.Eventually.of_forall hb)
    unfold signedIntegral
    rw [MeasureTheory.SignedMeasure.totalVariation_eq_variation]
    refine this.trans ?_
    have h0 : 0 ≤ (signedDiff μ ν hμ hν).variation.real Set.univ := MeasureTheory.measureReal_nonneg
    calc sSup (derivativeNorms D) * ‖ContinuousLinearMap.mul ℝ ℝ‖ * (signedDiff μ ν hμ hν).variation.real Set.univ
        ≤ sSup (derivativeNorms D) * 1 * (signedDiff μ ν hμ hν).variation.real Set.univ := by gcongr
      _ = _ := by ring
  rw [← Real.norm_eq_abs, hf μ ν hμ hν]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν)))
    (C := sSup (derivativeNorms D) * (signedDiff μ ν hμ hν).totalVariation.real Set.univ)
    (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hpt t ht)
  simpa using this


