import OMAStatements.S_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => (Complex.I * lambda * (s : ℂ))) (Complex.I * lambda) t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * lambda)
      simpa using this
    have h2 := (h1.cexp).mul_const u₀
    exact h2.congr_deriv (by ring)
  · rw [norm_mul, Complex.norm_exp]
    simp
