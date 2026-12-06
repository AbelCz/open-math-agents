import OMAStatements.S_arxiv_2104_09401

-- Problem: Simultaneous inference for partial areas under receiver operating curves -- with a view towards efficiency
-- Upstream: formal-conjectures statements/arxiv-2104.09401.lean:0 (declaration OMA.S_arxiv_2104_09401.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  set μ := F i
  set ν := G i
  set A := a i
  set B := b i
  have hmeas : MeasurableSet {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2} := by
    refine MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
      (MeasurableSet.inter (measurableSet_lt measurable_fst measurable_snd)
      (measurableSet_le measurable_snd measurable_const))
  have hset : {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ B} = {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2} := rfl
  rw [hset]
  have hslice : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2}) =
      (Ioc A B).indicator (fun x => ν (Ioc x B)) x := by
    intro x
    by_cases hx : x ∈ Ioc A B
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hx.1, h1, h2⟩
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by linarith⟩
      rw [this]; simp
  have hprod : (μ.prod ν) {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2} =
      ∫⁻ x, (Ioc A B).indicator (fun x => ν (Ioc x B)) x ∂μ := by
    rw [Measure.prod_apply hmeas]
    exact lintegral_congr hslice
  have hfin : ∀ x, ν (Ioc x B) ≠ ⊤ := fun x => measure_ne_top _ _
  have hind_meas : Measurable fun x => (Ioc A B).indicator (fun x => ν (Ioc x B)) x := by
    have : (fun x => (Ioc A B).indicator (fun x => ν (Ioc x B)) x) =
        fun x => ν (Prod.mk x ⁻¹' {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2}) := by
      funext x; rw [hslice]
    rw [this]
    exact measurable_measure_prodMk_left hmeas
  have hreal : (μ.prod ν).real {z : ℝ × ℝ | A < z.1 ∧ z.1 < z.2 ∧ B ≥ z.2} =
      ∫ x, ((Ioc A B).indicator (fun x => ν (Ioc x B)) x).toReal ∂μ := by
    rw [Measure.real, hprod, integral_toReal hind_meas.aemeasurable]
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ioc A B
    · rw [Set.indicator_of_mem hx]; exact measure_lt_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_lt_top
  rw [hreal]
  have : ∀ x, ((Ioc A B).indicator (fun x => ν (Ioc x B)) x).toReal =
      (Ioc A B).indicator (fun x => ν.real (Iic B) - ν.real (Iic x)) x := by
    intro x
    by_cases hx : x ∈ Ioc A B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hsub : Ioc x B = Iic B \ Iic x := by
        ext y; simp [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic, not_le, and_comm]
      rw [hsub]
      simp only [Measure.real]
      rw [        measure_diff (Set.Iic_subset_Iic.2 hx.2) measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (measure_mono (Set.Iic_subset_Iic.2 hx.2)) (measure_ne_top _ _)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  simp only [this]
  rw [integral_indicator measurableSet_Ioc]
