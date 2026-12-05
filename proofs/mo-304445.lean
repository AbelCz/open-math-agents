import OMAStatements.S_mo_304445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  have hd : DifferentiableAt ℂ riemannZeta (2 * 0) := by
    apply differentiableAt_riemannZeta
    norm_num
  have h1 : deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0 = 4 * deriv riemannZeta 0 := by
    have h2 : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (2 * deriv riemannZeta 0) 0 := by
      have := (hasDerivAt_id (0:ℂ)).const_mul (2:ℂ)
      have := HasDerivAt.scomp (0:ℂ) hd.hasDerivAt this
      have h4 : HasDerivAt (fun s : ℂ => riemannZeta (2 * s)) (deriv riemannZeta (2 * 0) * 2) 0 :=
        HasDerivAt.comp (0:ℂ) hd.hasDerivAt ((hasDerivAt_id (0:ℂ)).const_mul (2:ℂ) |>.congr_deriv (by simp))
      simpa [mul_comm] using h4
    have h3 := h2.const_mul 2
    rw [h3.deriv]; ring
  rw [h1, deriv_riemannZeta_zero] at h
  have e : (-(4 * (-Complex.log (2 * (Real.pi:ℂ)) / 2))) = ((2 * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    have : Complex.log (2 * (Real.pi:ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      have := Complex.ofReal_log (x := 2 * Real.pi) (by positivity)
      push_cast at this
      exact this.symm
    rw [this]; push_cast; ring
  rw [e, ← Complex.ofReal_exp, two_mul, Real.exp_add, Real.exp_log (by positivity)] at h
  have h' : ((2 * Real.pi) * (2 * Real.pi) : ℝ) = 2 * Real.pi := by exact_mod_cast h
  have hp := Real.pi_gt_three
  nlinarith
