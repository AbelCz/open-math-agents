import OMAStatements.S_mo_402560

theorem OMA.solution : type_of% @OMA.S_mo_402560.main := by
  refine ⟨Ideal.span {Polynomial.X - Polynomial.C (1:ℂ)}, ?_, ?_⟩
  · intro h
    rw [Ideal.span_singleton_eq_top] at h
    have := Polynomial.natDegree_eq_zero_of_isUnit h
    rw [Polynomial.natDegree_X_sub_C] at this
    omega
  · intro f hf hper hJ
    have hmem : (Polynomial.X - Polynomial.C (1:ℂ)) ∈ Ideal.span {Polynomial.X - Polynomial.C (1:ℂ)} :=
      Ideal.subset_span rfl
    have hd : ∀ t, deriv f t = f t := by
      intro t
      have := hJ _ hmem t
      rw [Polynomial.natDegree_X_sub_C] at this
      simp [Finset.sum_range_succ, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one] at this
      have h2 : deriv f t - f t = 0 := by linear_combination this
      linear_combination h2
    have hdiff : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
    have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(s:ℂ)) * f s) 0 t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(s:ℂ))) (-Complex.exp (-(t:ℂ))) t := by
        have h0 : HasDerivAt (fun s : ℝ => -(s:ℂ)) (-1) t := (Complex.ofRealCLM.hasDerivAt (x := t)).neg
        have := h0.cexp
        simpa using this
      have := h1.mul (hdiff t).hasDerivAt
      rw [hd t] at this
      exact this.congr_deriv (by ring)
    have hconst : ∀ t : ℝ, Complex.exp (-(t:ℂ)) * f t = f 0 := by
      intro t
      have := is_const_of_deriv_eq_zero (f := fun s : ℝ => Complex.exp (-(s:ℂ)) * f s)
        (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) t 0
      simpa using this
    have h1 := hconst 1
    have h0 : f 1 = f 0 := by simpa using hper 0
    rw [h0] at h1
    have : f 0 * (Complex.exp (-1) - 1) = 0 := by
      push_cast at h1; linear_combination h1
    have hne : Complex.exp (-1) - 1 ≠ 0 := by
      intro h
      have h' : Complex.exp (-1) = 1 := by linear_combination h
      have := congrArg (fun z => ‖z‖) h'
      simp [Complex.norm_exp] at this
    have hf0 : f 0 = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hne
    funext t
    have := hconst t
    rw [hf0] at this
    simpa [Complex.exp_ne_zero] using this
