import OMAStatements.S_arxiv_2611_25844

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hR : 0 < OMA.S_arxiv_2611_25844.radius x := by
    unfold OMA.S_arxiv_2611_25844.radius
    have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  have harg : z / Real.sqrt (1 - x ^ 2) = z * OMA.S_arxiv_2611_25844.radius x := by
    unfold OMA.S_arxiv_2611_25844.radius
    ring
  rw [harg]
  generalize OMA.S_arxiv_2611_25844.radius x = R at hR ⊢
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Real.sinc_zero, Complex.ofReal_one]
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hF : ∀ ξ : ℝ, HasDerivAt
        (fun ξ : ℝ => Complex.exp ((z * ξ : ℝ) * Complex.I) / ((z : ℂ) * Complex.I))
        (Complex.exp ((z * ξ : ℝ) * Complex.I)) ξ := by
      intro ξ
      have h0 : HasDerivAt (fun ξ : ℝ => ((z * ξ : ℝ) : ℂ)) (z : ℂ) ξ := by
        have h := ((hasDerivAt_id ξ).const_mul z).ofReal_comp
        simpa using h
      have h1 : HasDerivAt (fun ξ : ℝ => ((z * ξ : ℝ) : ℂ) * Complex.I) ((z : ℂ) * Complex.I) ξ :=
        h0.mul_const Complex.I
      have h2 := (h1.cexp).div_const ((z : ℂ) * Complex.I)
      exact h2.congr_deriv (mul_div_cancel_right₀ _ (mul_ne_zero hzc Complex.I_ne_zero))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hF ξ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [Real.sinc_of_ne_zero (mul_ne_zero hz hR.ne')]
    push_cast
    have e1 : Complex.exp (((z : ℂ) * (R : ℂ)) * Complex.I) =
        Complex.cos ((z : ℂ) * (R : ℂ)) + Complex.sin ((z : ℂ) * (R : ℂ)) * Complex.I :=
      Complex.exp_mul_I _
    have e2 : Complex.exp (((z : ℂ) * -(R : ℂ)) * Complex.I) =
        Complex.cos ((z : ℂ) * (R : ℂ)) - Complex.sin ((z : ℂ) * (R : ℂ)) * Complex.I := by
      rw [Complex.exp_mul_I, mul_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [e1, e2]
    field_simp
    ring
