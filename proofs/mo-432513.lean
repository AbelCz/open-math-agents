import OMAStatements.S_mo_432513

-- Problem: Minimum of random walks
-- Upstream: formal-conjectures statements/mo-432513.lean:0 (declaration OMA.S_mo_432513.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hind hmeas hdist times b
  let S : Set (ℕ → ℝ) := {x | ∀ t ∈ times, b t < x t}
  have hS : MeasurableSet S := by
    have : S = ⋂ t ∈ times, {x : ℕ → ℝ | b t < x t} := by
      ext x; simp [S]
    rw [this]
    refine Finset.measurableSet_biInter _ (fun t _ => ?_)
    exact measurableSet_lt measurable_const (measurable_pi_apply t)
  have hset : {ω | ∀ t ∈ times, b t < (Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (M + 1) => X i ω t))} = ⋂ i, X i ⁻¹' S := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, S]
    constructor
    · intro h i t ht
      exact lt_of_lt_of_le (h t ht) (Finset.inf'_le _ (Finset.mem_univ i))
    · intro h t ht
      exact (Finset.lt_inf'_iff _).2 (fun i _ => h i t ht)
  rw [hset]
  have h1 : μ (⋂ i, X i ⁻¹' S) = ∏ i, μ (X i ⁻¹' S) :=
    hind.meas_iInter (fun i => ⟨S, hS, rfl⟩)
  have h2 : ∀ i, μ (X i ⁻¹' S) = μ (X 0 ⁻¹' S) := by
    intro i
    rw [← Measure.map_apply_of_aemeasurable (hmeas i).aemeasurable hS,
      ← Measure.map_apply_of_aemeasurable (hmeas 0).aemeasurable hS, hdist i]
  rw [h1]
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
