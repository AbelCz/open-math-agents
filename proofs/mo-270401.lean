import OMAStatements.S_mo_270401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401.main) := by
  intro h
  obtain ⟨r, hr, ⟨e⟩⟩ := h 1 1 rfl
  have h1 : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)}) := by
    rw [Ideal.Quotient.subsingleton_iff]
    simp
  have h2 : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r}) := e.toEquiv.subsingleton
  rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top] at h2
  apply hr.not_isUnit
  rw [MvPolynomial.isUnit_iff] at h2 ⊢
  obtain ⟨h0, hn⟩ := h2
  rw [MvPolynomial.coeff_map] at h0
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  refine ⟨?_, fun i hi => ?_⟩
  · have : algebraMap ℚ ℝ (r.coeff 0) ≠ 0 := h0.ne_zero
    rw [isUnit_iff_ne_zero]
    intro hz; apply this; rw [hz]; simp
  · have := hn i hi
    rw [MvPolynomial.coeff_map] at this
    have h3 := this.eq_zero
    have : r.coeff i = 0 := hinj (by rw [h3]; simp)
    rw [this]; exact IsNilpotent.zero
