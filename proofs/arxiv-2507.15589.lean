import OMAStatements.S_arxiv_2507_15589

-- Problem: Tightness of approximations to metrics on non-simple conformal loop ensemble gaskets
-- Upstream: formal-conjectures statements/arxiv-2507.15589.lean:0 (declaration OMA.S_arxiv_2507_15589.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2507_15589 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hXm hX01 hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : Measurable (fun w => ∑ i, X i w) := Finset.measurable_sum _ (fun i _ => hXm i)
  set A : Set Ω := {w | r * N ≤ ∑ i, X i w} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hS
  have hXs : ∀ i, MeasurableSet {w | X i w = 1} := fun i => hXm i (measurableSet_singleton 1)
  have hXint : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    have : (fun w => X i w) = {w | X i w = 1}.indicator (1 : Ω → ℝ) := by
      funext w
      rcases hX01 i w with h | h <;> simp [h, Set.indicator]
    rw [this, integral_indicator_one (hXs i)]
  have hXi : ∀ i, Integrable (fun w => X i w) μ := by
    intro i
    refine (integrable_const (1 : ℝ)).mono' (hXm i).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro w
    rcases hX01 i w with h | h <;> simp [h]
  have hSint : ∫ w, ∑ i, X i w ∂μ = ∑ i, μ.real {w | X i w = 1} := by
    rw [integral_finsetSum _ (fun i _ => hXi i)]
    exact Finset.sum_congr rfl (fun i _ => hXint i)
  have hlow : (N : ℝ) * p ≤ ∑ i, μ.real {w | X i w = 1} := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin N)) (fun i => μ.real {w | X i w = 1}) p
      (fun i _ => hp i)
    simpa using this
  have hpt : ∀ w, ∑ i, X i w ≤ r * N + N * A.indicator (1 : Ω → ℝ) w := by
    intro w
    have hle : ∑ i, X i w ≤ N := by
      calc ∑ i, X i w ≤ ∑ _i : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => by rcases hX01 i w with h | h <;> simp [h])
        _ = N := by simp
    by_cases hw : w ∈ A
    · simp [Set.indicator, hw]
      have : r * N + N ≥ N := by nlinarith
      linarith
    · simp only [Set.indicator, hw, if_false, mul_zero, add_zero]
      exact (not_le.mp hw).le
  have hAi : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hAm
  have hint : ∫ w, ∑ i, X i w ∂μ ≤ ∫ w, (r * N + N * A.indicator (1 : Ω → ℝ) w) ∂μ := by
    apply integral_mono
    · exact integrable_finsetSum _ (fun i _ => hXi i)
    · exact (integrable_const _).add (hAi.const_mul _)
    · exact hpt
  have hR : ∫ w, (r * N + N * A.indicator (1 : Ω → ℝ) w) ∂μ = r * N + N * μ.real A := by
    rw [integral_add (integrable_const _) (hAi.const_mul _),
      integral_const_mul (N : ℝ) (fun w => A.indicator (1 : Ω → ℝ) w), integral_indicator_one hAm]
    simp [mul_comm]
  rw [hSint, hR] at hint
  nlinarith


