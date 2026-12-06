import OMAStatements.S_arxiv_2402_10657

-- Problem: Existence of a minimizer to the particle number-Casimir functional for the Einstein-Vlasov system
-- Upstream: formal-conjectures statements/arxiv-2402.10657.lean:0 (declaration OMA.S_arxiv_2402_10657.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2402_10657 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass
  intro M σM
  have hM : M = totalMass ρ := rfl
  have hM0 : 0 < M := hMass
  have hpi := Real.pi_pos
  have hσM : σM = 3 / (32 * Real.pi * M ^ 2) := rfl
  have hσM0 : 0 < σM := by rw [hσM]; positivity
  have KL : ∀ r : ℝ, 0 < r → 0 ≤ enclosedMass ρ r ∧ enclosedMass ρ r ≤ M ∧
      ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → enclosedMass ρ r ≤ 4 * Real.pi * (σ * r ^ 3 / 3) := by
    intro r hr
    have hfi : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioc 0 r) :=
      hInt.mono_set Set.Ioc_subset_Ioi_self
    have hnn : ∀ t ∈ Ioc (0:ℝ) r, 0 ≤ t ^ 2 * ρ t := fun t ht =>
      mul_nonneg (sq_nonneg t) (hρ t ht.1.le)
    have hen : enclosedMass ρ r = 4 * Real.pi * ∫ t in Ioc 0 r, t ^ 2 * ρ t := by
      unfold enclosedMass
      rw [intervalIntegral.integral_of_le hr.le]
    refine ⟨?_, ?_, ?_⟩
    · rw [hen]
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc hnn)
    · rw [hen, hM]
      unfold totalMass
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply setIntegral_mono_set hInt
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht =>
          mul_nonneg (sq_nonneg t) (hρ t (le_of_lt ht))))
      · exact (Set.Ioc_subset_Ioi_self).eventuallyLE
    · intro σ hσ
      rw [hen]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg : IntegrableOn (fun t : ℝ => σ * t ^ 2) (Ioc 0 r) :=
        (Continuous.integrableOn_Ioc (by fun_prop))
      calc ∫ t in Ioc 0 r, t ^ 2 * ρ t ≤ ∫ t in Ioc 0 r, σ * t ^ 2 := by
            apply setIntegral_mono_on hfi hg measurableSet_Ioc
            intro t ht
            have := hσ t ht.1.le
            nlinarith [sq_nonneg t]
        _ = σ * r ^ 3 / 3 := by
            rw [← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul]
            simp
            ring
  have cube : ∀ x t : ℝ, 0 ≤ x → 0 ≤ t → x ^ 3 ≤ t → x ≤ t ^ ((1:ℝ) / 3) := by
    intro x t hx ht h
    have h3 : (t ^ ((1:ℝ) / 3)) ^ 3 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (by norm_num : (3:ℕ) ≠ 0)
    linarith
  have key : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r : ℝ, 0 < r →
      0 ≤ σ ∧ 2 * enclosedMass ρ r / r ≤ 8 * Real.pi * σ * r ^ 2 / 3 ∧
        2 * enclosedMass ρ r / r ≤ 2 * M / r ∧
        (2 * enclosedMass ρ r / r) ^ 3 ≤ σ / σM := by
    intro σ hσ r hr
    obtain ⟨h0, h1, h2⟩ := KL r hr
    have hσ0 : 0 ≤ σ := le_trans (hρ 0 le_rfl) (hσ 0 le_rfl)
    have ha : 2 * enclosedMass ρ r / r ≤ 8 * Real.pi * σ * r ^ 2 / 3 := by
      have := h2 σ hσ
      rw [div_le_iff₀ hr]
      nlinarith [this]
    have hb : 2 * enclosedMass ρ r / r ≤ 2 * M / r := by
      apply div_le_div_of_nonneg_right _ hr.le
      linarith
    refine ⟨hσ0, ha, hb, ?_⟩
    have hx : 0 ≤ 2 * enclosedMass ρ r / r := by positivity
    have e3 : (2 * enclosedMass ρ r / r) ^ 3 ≤ (8 * Real.pi * σ * r ^ 2 / 3) * (2 * M / r) ^ 2 := by
      calc (2 * enclosedMass ρ r / r) ^ 3 = (2 * enclosedMass ρ r / r) * (2 * enclosedMass ρ r / r) ^ 2 := by ring
        _ ≤ (8 * Real.pi * σ * r ^ 2 / 3) * (2 * M / r) ^ 2 := by
          apply mul_le_mul ha (pow_le_pow_left₀ hx hb 2) (by positivity) (by positivity)
    refine e3.trans (le_of_eq ?_)
    rw [hσM]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ hle r hr
    obtain ⟨hσ0, _, _, h3⟩ := key σ hσ r hr
    apply cube _ _ (by obtain ⟨h0, _⟩ := KL r hr; unfold enclosedMass at *; positivity) (by positivity) h3
  · intro σ hσ hlt r hr
    obtain ⟨hσ0, _, _, h3⟩ := key σ hσ r hr
    have hlt1 : σ / σM < 1 := by rw [div_lt_one hσM0]; exact hlt
    refine ⟨cube _ _ (by obtain ⟨h0, _⟩ := KL r hr; unfold enclosedMass at *; positivity) (by positivity) h3, ?_⟩
    exact Real.rpow_lt_one (by positivity) hlt1 (by norm_num)
  · intro hσ r hr heq
    obtain ⟨hσ0, ha, hb, _⟩ := key σM hσ r hr
    rw [heq] at ha hb
    rw [hσM] at ha
    have hr2 : r ≤ 2 * M := by
      rw [le_div_iff₀ hr] at hb; linarith
    have hr1 : 2 * M ≤ r := by
      rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 3)] at ha
      by_contra h
      push_neg at h
      field_simp at ha
      nlinarith [mul_pos hr hr, h, hM0, ha, mul_pos hM0 hr]
    linarith


