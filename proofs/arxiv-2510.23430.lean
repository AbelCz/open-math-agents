import OMAStatements.S_arxiv_2510_23430

-- Problem: On the Martin boundary for discrete TASEP
-- Upstream: formal-conjectures statements/arxiv-2510.23430.lean:0 (declaration OMA.S_arxiv_2510_23430.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y hp hp1 hx1 hxp hy hxy
  refine ⟨?_, ?_⟩
  · intro z hz
    have h1y : (0:ℝ) < 1 + y := by linarith
    have h1yc : (1 + (y:ℂ)) ≠ 0 := by exact_mod_cast h1y.ne'
    set r : ℂ := (y:ℂ) * z / (1 + y) with hr
    have hrn : ‖r‖ < 1 := by
      rw [hr, norm_div, norm_mul, Complex.norm_real]
      have : ‖(1 + (y:ℂ))‖ = 1 + y := by
        have : (1 + (y:ℂ)) = ((1 + y : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1y]
      rw [this, Real.norm_eq_abs, abs_of_nonneg hy, div_lt_one h1y]
      nlinarith [norm_nonneg z]
    have hg := (hasSum_geometric_of_norm_lt_one hrn).mul_left (((y:ℂ) - x) * z / (1 + y)^2)
    have h1r : (1 - r) ≠ 0 := by
      intro h; have : r = 1 := by linear_combination -h
      rw [this] at hrn; simp at hrn
    have hden : (1 - (y:ℂ) * (z - 1)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      nlinarith [Complex.re_le_norm z, abs_le.mp (Complex.abs_re_le_norm z)]
    have e2 : (1 - x * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y)
        = ((y:ℂ) - x) * z / (1 + y)^2 * (1 - r)⁻¹ := by
      have hW : (1 + (y:ℂ) - y * z) ≠ 0 := by
        intro h; apply hden; linear_combination h
      rw [hr]
      have h3 : (1 - (y:ℂ) * z / (1 + y)) = (1 + y - y * z) / (1 + y) := by field_simp
      rw [h3, inv_div]
      have h4 : (1 - (y:ℂ) * (z - 1)) = 1 + y - y * z := by ring
      rw [h4]
      obtain ⟨W, hWd⟩ : ∃ W : ℂ, W = 1 + y - y * z := ⟨_, rfl⟩
      rw [← hWd] at hW ⊢
      field_simp
      rw [hWd]
      ring
    have e1 : (fun m : ℕ => ((OMA.S_arxiv_2510_23430.coeff x y m : ℝ) : ℂ) * z ^ (m + 1))
        = fun i => ((y:ℂ) - x) * z / (1 + y)^2 * r ^ i := by
      ext m
      rw [hr]; simp only [OMA.S_arxiv_2510_23430.coeff]; push_cast
      rw [div_pow, mul_pow]
      field_simp
      ring
    rw [e1, e2]; exact hg
  · intro m
    unfold OMA.S_arxiv_2510_23430.coeff
    have : 0 ≤ y - x := by linarith
    positivity
