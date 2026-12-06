import OMAStatements.S_arxiv_2207_11625

-- Problem: Hausdorff Dimension of the Brownian Earthworm (WXML Winter 2017 Report)
-- Upstream: formal-conjectures statements/arxiv-2207.11625.lean:0 (declaration OMA.S_arxiv_2207_11625.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  refine ⟨?_, ?_⟩
  · intro δ hδ0 hδ1
    have hδtop : δ ≠ ⊤ := ne_top_of_lt hδ1
    have hc0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδ0 hδtop).ne'
    have hctop : δ ^ (t - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hδtop
    have hpt : ∀ U : Set (EuclideanSpace ℝ (Fin n)),
        (if Metric.ediam U < δ then Metric.ediam U ^ t else ⊤) ≤
          δ ^ (t - s) * (if Metric.ediam U < δ then Metric.ediam U ^ s else ⊤) := by
      intro U
      by_cases hU : Metric.ediam U < δ
      · simp only [hU, if_true]
        have e1 : Metric.ediam U ^ t = Metric.ediam U ^ s * Metric.ediam U ^ (t - s) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hs (by linarith)]
          congr 1; ring
        rw [e1, mul_comm]
        gcongr
      · simp only [hU, if_false]
        rw [ENNReal.mul_top hc0]
    have hpt' : ∀ U : Set (EuclideanSpace ℝ (Fin n)),
        (⨆ _ : U.Nonempty, (if Metric.ediam U < δ then Metric.ediam U ^ t else ⊤)) ≤
          δ ^ (t - s) * ⨆ _ : U.Nonempty, (if Metric.ediam U < δ then Metric.ediam U ^ s else ⊤) := by
      intro U
      by_cases hne : U.Nonempty
      · simp only [ciSup_pos hne]
        exact hpt U
      · simp [hne]
    unfold OMA.S_arxiv_2207_11625.cutoffCost
    rw [MeasureTheory.OuterMeasure.boundedBy_apply, MeasureTheory.OuterMeasure.boundedBy_apply,
      ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun T => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 hctop]
    refine le_iInf fun hT => ?_
    rw [← ENNReal.tsum_mul_left]
    refine le_trans ?_ (ENNReal.tsum_le_tsum fun k => hpt' (T k))
    exact iInf₂_le T hT
  · intro h
    rcases MeasureTheory.Measure.hausdorffMeasure_zero_or_top hst A with h0 | h0
    · exact h0
    · exact absurd h0 h


