import OMAStatements.S_mo_292846

-- Problem: Continuity of the conditional expectation
-- Upstream: formal-conjectures statements/mo-292846.lean:0 (declaration OMA.S_mo_292846.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_292846.main := by
  intro Ω E F _ _ _ _ _ _ _ _ _ _ _ _ μ _ X Y ν p b hY hX hp hcd hcont hb hbi
  refine ⟨fun y => ∫ x, (p y x : ℝ) • x ∂ν, ?_, ?_⟩
  · refine continuous_of_dominated (bound := b) (fun y => ?_) (fun y => ?_) hbi ?_
    · exact ((hp y).coe_nnreal_real.aestronglyMeasurable).smul
        measurable_id.aestronglyMeasurable
    · filter_upwards [hb y] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hx
    · filter_upwards [hcont] with x hx
      exact hx.smul continuous_const
  · have h1 := condExp_ae_eq_integral_condDistrib (μ := μ) (X := Y) (Y := X) hY hX.aemeasurable
      (f := id) measurable_id.stronglyMeasurable hX
    have h2 := ae_of_ae_map hY.aemeasurable hcd
    refine Filter.EventuallyEq.trans ?_ h1.symm
    filter_upwards [h2] with ω hω
    simp only [Function.comp_apply]
    rw [hω, integral_withDensity_eq_integral_smul (hp _)]
    rfl
