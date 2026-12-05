import OMAStatements.S_mo_89044

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  intro u
  have hc : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have hu : u = fun y => 1 / Real.sqrt 2 * Real.cosh⁻¹ y := by
    funext y; simp [u, div_eq_mul_inv]
  have h1 : deriv u = fun x => -(1 / Real.sqrt 2) * (Real.sinh x / Real.cosh x ^ 2) := by
    funext x
    have h := ((Real.hasDerivAt_cosh x).inv (hc x)).const_mul (1 / Real.sqrt 2)
    rw [hu, h.deriv]
    ring
  have h2 : deriv (deriv u) 0 = -(1 / Real.sqrt 2) := by
    rw [h1]
    have h := ((Real.hasDerivAt_sinh 0).div ((Real.hasDerivAt_cosh 0).pow 2) (pow_ne_zero 2 (hc 0))).const_mul (-(1 / Real.sqrt 2))
    have h' := h.deriv
    simp only [Real.sinh_zero, Real.cosh_zero] at h'
    rw [show (fun x : ℝ => -(1 / Real.sqrt 2) * (Real.sinh x / Real.cosh x ^ 2)) = fun y => -(1 / Real.sqrt 2) * ((Real.sinh / Real.cosh ^ 2) y) from rfl, h']
    simp
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [h2, u, Real.cosh_zero, div_one]
  intro h
  field_simp at h
  nlinarith [hs2, hs]
