import OMAStatements.S_mo_414620

open OMA.S_mo_414620 MeasureTheory

lemma tilt_null {k n : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (φ : Fin n → (Fin k → ℝ) → ℝ) (hφ : ∀ i, Measurable (φ i))
    (U : Set (Fin n → ℝ)) (b : Fin k → ℝ) (h : InFamily μ φ U (Measure.dirac b)) :
    μ {b}ᶜ = 0 := by
  obtain ⟨-, C, hC, x, -, hx⟩ := h
  have hmeas : Measurable fun ω : Fin k → ℝ =>
      ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i ω)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine measurable_const.mul (Real.measurable_exp.comp ?_)
    exact (Finset.measurable_sum _ fun i _ => measurable_const.mul (hφ i)).neg
  have hac : μ ≪ Measure.dirac b := by
    rw [hx]
    unfold exponentialTilt
    refine withDensity_absolutelyContinuous' hmeas.aemeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    have : 0 < C * Real.exp (-∑ i, x i * φ i ω) := mul_pos hC (Real.exp_pos _)
    simpa using this
  apply hac
  rw [Measure.dirac_apply' _ (measurableSet_singleton b).compl]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro h
    by_contra hk
    have hμ : InFamily μ φ U μ :=
      ⟨inferInstance, 1, one_pos, 0, hU, by simp [exponentialTilt]⟩
    have hd : ∀ b : Fin k → ℝ, InFamily μ φ U (Measure.dirac b) := by
      intro b
      have := h μ hμ 0 b
      simpa [Measure.map_const] using this
    have h0 := tilt_null μ φ hφ U 0 (hd 0)
    have h1 := tilt_null μ φ hφ U 1 (hd 1)
    have hne : (0 : Fin k → ℝ) ≠ 1 := by
      intro e
      have := congrFun e ⟨0, Nat.pos_of_ne_zero hk⟩
      simp at this
    have hcov : (Set.univ : Set (Fin k → ℝ)) ⊆ {0}ᶜ ∪ {1}ᶜ := by
      intro y _
      by_cases hy : y = 0
      · right; simp [hy, hne]
      · left; simpa using hy
    have : μ Set.univ ≤ 0 := by
      calc μ Set.univ ≤ μ ({0}ᶜ ∪ {1}ᶜ) := measure_mono hcov
        _ ≤ μ {0}ᶜ + μ {1}ᶜ := measure_union_le _ _
        _ = 0 := by rw [h0, h1, add_zero]
    simp at this
  · rintro rfl ν hν A b
    have : (fun x : Fin 0 → ℝ => A x + b) = id := by
      funext x; exact Subsingleton.elim _ _
    rw [this, Measure.map_id]
    exact hν
