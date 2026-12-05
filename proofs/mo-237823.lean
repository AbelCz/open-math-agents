import OMAStatements.S_mo_237823
open Complex

lemma hasG (f : ℂ → ℂ) (z c : ℂ) (hc : HasDerivAt f c (star z)) :
    HasFDerivAt (𝕜 := ℝ) (fun w => f (star w))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).comp
          (Complex.conjCLE.toContinuousLinearMap)) z := by
  have h1 : HasFDerivAt (𝕜 := ℝ) f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) (star z) :=
    hc.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun w : ℂ => star w) (Complex.conjCLE.toContinuousLinearMap) z :=
    Complex.conjCLE.hasFDerivAt
  exact h1.comp z h2

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hz hzs h0 h0s F
  have hss : star (star z) = z := star_star z
  refine ⟨?_, ?_⟩
  · simp only [F, hss]
    field_simp
  · obtain ⟨c, hc⟩ : ∃ c, HasDerivAt f c (star z) := ⟨_, hzs.hasDerivAt⟩
    have hcd : deriv f (star z) = c := hc.deriv
    rw [hcd]
    have hGr := hasG f z c hc
    set G : ℂ → ℂ := fun w => f (star w) with hG
    constructor
    · intro hF
      have hFz : F z ≠ 0 := div_ne_zero h0 h0s
      have hcont : ContinuousAt F z := hF.continuousAt
      have hev : ∀ᶠ w in nhds z, F w ≠ 0 := hcont.eventually_ne hFz
      have heq : G =ᶠ[nhds z] fun w => f w / F w := by
        filter_upwards [hev] with w hw
        have hGw : G w ≠ 0 := by
          intro h; apply hw; simp [F, hG] at h ⊢; simp [h]
        have hfw : f w ≠ 0 := by
          intro h; apply hw; simp [F, h]
        simp only [F, hG] at hw hGw ⊢
        field_simp
      have hGd : DifferentiableAt ℂ G z :=
        (DifferentiableAt.congr_of_eventuallyEq (hz.div hF hFz) heq)
      have h3 := hGd.hasFDerivAt.restrictScalars ℝ
      have h4 := hGr.unique h3
      have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h4
      have e2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h4
      simp at e1 e2
      rw [← e1] at e2
      have h5 : I * c = 0 := by linear_combination (-1/2 : ℂ) * e2
      exact (mul_eq_zero.mp h5).resolve_left I_ne_zero
    · intro h0c
      subst h0c
      have : HasDerivAt G 0 z := by
        rw [hasDerivAt_iff_isLittleO]
        simpa using hGr.isLittleO
      exact hz.div this.differentiableAt h0s
