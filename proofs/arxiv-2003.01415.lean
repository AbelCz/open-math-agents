import OMAStatements.S_arxiv_2003_01415

-- Problem: Online Sinkhorn: Optimal Transport distances from sample streams
-- Upstream: formal-conjectures statements/arxiv-2003.01415.lean:0 (declaration OMA.S_arxiv_2003_01415.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415.main := by
  intro X _ _ _ _ c hc μ ν _ _ f x
  have L : ∀ (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (lo hi : ℝ), lo ≤ 0 → 0 ≤ hi →
      (∀ z, lo ≤ F z ∧ F z ≤ hi) →
      -hi ≤ -Real.log (∫ z, Real.exp (F z) ∂μ) ∧ -Real.log (∫ z, Real.exp (F z) ∂μ) ≤ -lo := by
    intro μ _ F lo hi hlo hhi h
    by_cases hint : Integrable (fun z => Real.exp (F z)) μ
    · have h1 : Real.exp lo ≤ ∫ z, Real.exp (F z) ∂μ := by
        have := integral_mono (integrable_const (Real.exp lo)) hint
          (fun z => Real.exp_le_exp.2 (h z).1)
        simpa using this
      have h2 : ∫ z, Real.exp (F z) ∂μ ≤ Real.exp hi := by
        have := integral_mono hint (integrable_const (Real.exp hi))
          (fun z => Real.exp_le_exp.2 (h z).2)
        simpa using this
      have hp : 0 < Real.exp lo := Real.exp_pos lo
      have h3 := Real.log_le_log hp h1
      have h4 := Real.log_le_log (hp.trans_le h1) h2
      rw [Real.log_exp] at h3 h4
      constructor <;> linarith
    · rw [integral_undef hint]
      simp
      exact ⟨hhi, hlo⟩
  have hbdd : BddAbove (range c) := (isCompact_range c.continuous).bddAbove
  have hcM : ∀ p, c p ≤ sSup (range c) := fun p => le_csSup hbdd ⟨p, rfl⟩
  have hM0 : 0 ≤ sSup (range c) := (hc (x, x)).trans (hcM _)
  have hf : ∀ z, |f z| ≤ ‖f‖ := fun z => by
    have := f.norm_coe_le_norm z
    rwa [Real.norm_eq_abs] at this
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  set M := sSup (range c)
  have hg : ∀ y, -‖f‖ ≤ OMA.S_arxiv_2003_01415.softTransform c μ f y ∧ OMA.S_arxiv_2003_01415.softTransform c μ f y ≤ ‖f‖ + M := by
    intro y
    have := L μ (fun z => f z - c (y, z)) (-‖f‖ - M) ‖f‖ (by linarith) hf0 (fun z => by
      have h1 := hf z
      have h2 := hcM (y, z)
      have h3 := hc (y, z)
      rw [abs_le] at h1
      constructor <;> linarith)
    unfold OMA.S_arxiv_2003_01415.softTransform
    constructor <;> linarith [this.1, this.2]
  have := L ν (fun y => OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y)) (-(‖f‖ + M)) (‖f‖ + M)
    (by linarith) (by linarith) (fun y => by
      have h1 := hg y
      have h2 := hcM (x, y)
      have h3 := hc (x, y)
      constructor <;> linarith [h1.1, h1.2])
  have e : OMA.S_arxiv_2003_01415.softTransform c ν (OMA.S_arxiv_2003_01415.softTransform c μ f) x = -Real.log (∫ y, Real.exp (OMA.S_arxiv_2003_01415.softTransform c μ f y - c (x, y)) ∂ν) := rfl
  rw [e, abs_le]
  constructor <;> linarith [this.1, this.2]


