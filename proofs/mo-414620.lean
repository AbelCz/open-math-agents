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


open MeasureTheory OMA.S_mo_414620

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro h
    by_contra hk
    have hμ : InFamily μ φ U μ := by
      refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
      simp [exponentialTilt]
    have key : ∀ b : Fin k → ℝ, 0 < μ {a : Fin k → ℝ | a = b} := by
      intro b
      have h1 := (h μ hμ 0 b).2
      obtain ⟨C, _, x, _, hx⟩ := h1
      by_contra hb
      have hb0 : μ {a : Fin k → ℝ | a = b} = 0 := by simpa using hb
      have hsing : μ {b} = 0 := by simpa using hb0
      have hprob : IsProbabilityMeasure (μ.map (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b)) :=
        (h μ hμ 0 b).1
      have hmap : (μ.map (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b)) {b} = 1 := by
        have : (fun x : Fin k → ℝ => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b) ⁻¹' {b} = Set.univ := by
          ext x; simp
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b), this]
        simp
      rw [hx] at hmap
      have hz : (exponentialTilt μ φ C x) {b} = 0 := by
        unfold exponentialTilt
        exact withDensity_absolutelyContinuous _ _ hsing
      rw [hz] at hmap
      exact zero_ne_one hmap
    have hc := Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id
    have hall : (Set.univ : Set (Fin k → ℝ)).Countable := by
      refine hc.mono ?_
      intro b _
      exact key b
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have hinj : Function.Injective (fun r : ℝ => (fun _ : Fin k => r)) := by
      intro r s hrs
      exact congrFun hrs ⟨0, hk'⟩
    have : (Set.univ : Set ℝ).Countable := by
      have := hall.preimage hinj
      simpa using this
    exact Cardinal.not_countable_real this
  · intro hk ν hν A b
    subst hk
    have : (fun x : Fin 0 → ℝ => A x + b) = id := by
      funext x; exact Subsingleton.elim _ _
    rw [this, Measure.map_id]
    exact hν
