import OMAStatements.S_mo_437064

-- Problem: Convolution between normal distribution and the maximum over $m$ Gaussian draws
-- Upstream: formal-conjectures statements/mo-437064.lean:0 (declaration OMA.S_mo_437064.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_437064 MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d ν C f
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hv2 : v / 2 ≠ 0 := by
    intro h; apply hv
    have : (v : ℝ≥0) = 0 := by
      have := congrArg (· * 2) h
      simpa using this
    exact this
  have h2v : 2 * v ≠ 0 := by simpa using hv
  have hid : ∀ x : ℝ, gaussianPDF 0 v x * gaussianPDF 0 v (x + d)
      = gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
    intro x
    unfold gaussianPDF gaussianPDFReal
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : ((2 * v : ℝ≥0) : ℝ) = 2 * (v : ℝ) := by push_cast; ring
    have e2 : ((v / 2 : ℝ≥0) : ℝ) = (v : ℝ) / 2 := by push_cast; ring
    rw [e1, e2]
    have hs : (√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹
        = (√(2 * Real.pi * (2 * v)))⁻¹ * (√(2 * Real.pi * (v / 2)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2
      · ring
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * v)) * Real.exp (-(x + d - 0) ^ 2 / (2 * v))
        = Real.exp (-(d - 0) ^ 2 / (2 * (2 * v))) * Real.exp (-(x - -d / 2) ^ 2 / (2 * (v / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v)) *
          ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(x + d - 0) ^ 2 / (2 * v)))
        = ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹) *
          (Real.exp (-(x - 0) ^ 2 / (2 * v)) * Real.exp (-(x + d - 0) ^ 2 / (2 * v))) := by ring
      _ = _ := by rw [hs, hexp]; ring
  have hfmeas : Measurable f := by
    have hm : Monotone (fun s : ℝ => cdf v s) := fun a b hab => measure_mono (Set.Iic_subset_Iic.2 hab)
    have h1 : Measurable (fun s : ℝ => cdf v s) := hm.measurable
    exact (h1.comp (measurable_id.add measurable_const)).pow_const r
  have hf1 : ∀ x, f x ≤ 1 := by
    intro x
    have : cdf v (x + d) ≤ 1 := prob_le_one
    exact pow_le_one₀ bot_le this
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hνdens : ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) :=
    gaussianReal_of_var_ne_zero _ hv2
  have hint : ∫⁻ x, f x ∂ν = ∫⁻ x, gaussianPDF (-d / 2) (v / 2) x * f x := by
    rw [hνdens, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfmeas]
    rfl
  have hconv : OMA.S_mo_437064.convolution v r d = C * ∫⁻ x, f x ∂ν := by
    rw [hint, ← lintegral_const_mul' _ _ hCtop]
    unfold OMA.S_mo_437064.convolution
    refine lintegral_congr (fun x => ?_)
    have h := hid x
    calc gaussianPDF 0 v x * (((r + 1 : ℕ) : ℝ≥0∞) * gaussianPDF 0 v (x + d) * cdf v (x + d) ^ r)
        = ((r + 1 : ℕ) : ℝ≥0∞) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * f x := by
          simp only [f]; ring
      _ = _ := by rw [h]; simp only [C]; ring
  refine ⟨hconv, fun S hS => ⟨?_, ?_⟩⟩
  · rw [hconv]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  · rw [hconv]
    have h1 : ∫⁻ x, f x ∂ν = ∫⁻ x in S, f x ∂ν + ∫⁻ x in Sᶜ, f x ∂ν :=
      (lintegral_add_compl _ hS).symm
    have h2 : ∫⁻ x in Sᶜ, f x ∂ν ≤ ν Sᶜ := by
      calc ∫⁻ x in Sᶜ, f x ∂ν ≤ ∫⁻ x in Sᶜ, 1 ∂ν := lintegral_mono hf1
        _ = ν Sᶜ := by simp
    rw [h1, mul_add]
    exact add_le_add_right (mul_le_mul_right h2 _) _
