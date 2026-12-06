import OMAStatements.S_mo_135036
theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  have h1 : ∀ t : ℝ, deriv (fun y : ℝ => u (y, t)) = fun y => (1 - t) * (1 + y^2)⁻¹ := by
    intro t
    funext y
    have : HasDerivAt (fun y : ℝ => u (y, t)) ((1 - t) * (1 + y^2)⁻¹) y := by
      have h := ((Real.hasDerivAt_arctan y).const_mul (1 - t)).const_add 10
      simpa [u, one_div] using h
    exact this.deriv
  have h2 : ∀ t x : ℝ, deriv (deriv (fun y : ℝ => u (y, t))) x = (1 - t) * (-(2 * x) / (1 + x^2)^2) := by
    intro t x
    rw [h1 t]
    have hne : (1 + x^2) ≠ 0 := by positivity
    have : HasDerivAt (fun y : ℝ => (1 - t) * (1 + y^2)⁻¹) ((1 - t) * (-(2 * x) / (1 + x^2)^2)) x := by
      have h := (((hasDerivAt_id x).pow 2).const_add 1).inv (by simpa using hne) |>.const_mul (1 - t)
      refine HasDerivAt.congr_deriv h ?_
      simp
    exact this.deriv
  have h3 : ∀ x t : ℝ, deriv (fun s : ℝ => u (x, s)) t = -Real.arctan x := by
    intro x t
    have : HasDerivAt (fun s : ℝ => u (x, s)) (-Real.arctan x) t := by
      have h := (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10
      simpa [u] using h
    exact this.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    rw [h2, h3]
    have hpos : 10 + (1 - t) * Real.arctan x ≠ 0 := by
      have a1 := Real.arctan_lt_pi_div_two x
      have a2 := Real.neg_pi_div_two_lt_arctan x
      have hpi := Real.pi_lt_four
      have : |(1 - t) * Real.arctan x| < 10 := by
        rw [abs_mul]
        have : |1 - t| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        have : |Real.arctan x| ≤ 2 := by rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg (1 - t), abs_nonneg (Real.arctan x)]
      have := (abs_lt.1 this).1
      intro h; linarith
    have hne : (1 + x^2) ≠ 0 := by positivity
    simp only [u, f, c]
    field_simp
    ring
  · intro a b hab
    simp only [u]
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro t _ _ a b hab
    simp only [f]
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro hm
    have := hm (show (0:ℝ) ≤ 1 by norm_num)
    simp only [u] at this
    have h01 := Real.arctan_strictMono (show (0:ℝ) < 1 by norm_num)
    norm_num at this
    linarith [Real.pi_pos]
