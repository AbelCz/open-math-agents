import OMAStatements.S_arxiv_1905_00383

-- Problem: Existence and uniqueness of the Liouville quantum gravity metric for $γ\in (0,2)$
-- Upstream: formal-conjectures statements/arxiv-1905.00383.lean:0 (declaration OMA.S_arxiv_1905_00383.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH hAF hAG hS f
  set G' : MeasurableSpace Ω := G ⊔ MeasurableSpace.generateFrom {E} with hG'
  have hgen : MeasurableSpace.generateFrom {E} ≤ m₀ := by
    apply MeasurableSpace.generateFrom_le
    intro t ht; rw [Set.mem_singleton_iff] at ht; subst ht; exact hE
  have hG'le : G' ≤ m₀ := sup_le hG hgen
  have hE' : MeasurableSet[G'] E :=
    (le_sup_right : MeasurableSpace.generateFrom {E} ≤ G') _
      (MeasurableSpace.measurableSet_generateFrom rfl)
  have hfm : Measurable[m₀] f := measurable_const.indicator (hH.inter hE)
  have hfint : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x; simp only [f, Set.indicator]; split_ifs <;> simp
  have hfE : f = E.indicator f := by
    funext x
    simp only [f, Set.indicator]
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ H <;> simp [hx, hy]
  have hg0 : μ[f | G'] =ᵐ[μ] E.indicator (μ[f | G']) := by
    have := condExp_indicator (m := G') (μ := μ) hfint hE'
    rw [← hfE] at this
    exact this
  have key : ∀ S, MeasurableSet[F] S → ∫ x in S, (μ[f | G']) x ∂μ = ∫ x in S, f x ∂μ := by
    intro S hSF
    have hSm : MeasurableSet[m₀] S := hF _ hSF
    have h1 : ∫ x in S, (μ[f | G']) x ∂μ = ∫ x in S ∩ E, (μ[f | G']) x ∂μ := by
      rw [integral_congr_ae (ae_restrict_of_ae hg0), setIntegral_indicator hE]
    have h2 : ∫ x in S ∩ E, (μ[f | G']) x ∂μ = ∫ x in S ∩ E, f x ∂μ :=
      setIntegral_condExp hG'le hfint (hS S hSF)
    have h3 : ∫ x in S, f x ∂μ = ∫ x in S ∩ E, f x ∂μ := by
      conv_lhs => rw [hfE]
      rw [setIntegral_indicator hE]
    rw [h1, h2, h3]
  have hmain : μ[μ[f | G'] | F] =ᵐ[μ] μ[f | F] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hF hfint ?_ ?_ ?_)
    · intro s _ _; exact integrable_condExp.integrableOn
    · intro s hs _
      rw [setIntegral_condExp hF integrable_condExp hs]
      exact key s hs
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  exact hmain.mono fun x hx => by simp only [Set.indicator, hx]
