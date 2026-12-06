import OMAStatements.S_arxiv_2311_04347

-- Problem: A smooth version of Landaus explicit formula
-- Upstream: formal-conjectures statements/arxiv-2311.04347.lean:0 (declaration OMA.S_arxiv_2311_04347.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hscale hs
  have ha : 0 < ((α : ℂ) + s - 1).re := by simp; linarith
  have hr : 0 < (1 / scale : ℝ) := by positivity
  have hscale' : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hint : mellin (OMA.S_arxiv_2311_04347.gammaWeight α scale) s =
      ∫ t in Set.Ioi (0:ℝ), ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α)⁻¹ *
        ((t : ℂ) ^ (((α : ℂ) + s - 1) - 1) * Complex.exp (-(((1 / scale : ℝ) : ℂ) * (t : ℂ)))) := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (Set.mem_Ioi.1 ht).ne'
    have hexp : ((Real.exp (-(t / scale)) : ℝ) : ℂ) =
        Complex.exp (-(((1 / scale : ℝ) : ℂ) * (t : ℂ))) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hcp : (t : ℂ) ^ (((α : ℂ) + s - 1) - 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ ((α : ℂ) - 1) := by
      rw [← Complex.cpow_add _ _ ht']
      congr 1
      ring
    simp only [OMA.S_arxiv_2311_04347.gammaWeight, smul_eq_mul]
    rw [hexp, hcp]
    ring
  rw [hint, MeasureTheory.integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr]
  have h1 : ((1 / scale : ℝ) : ℂ) = 1 / (scale : ℂ) := by push_cast; ring
  have h2 : (1 / ((1 / scale : ℝ) : ℂ)) = (scale : ℂ) := by rw [h1]; field_simp
  have h3 : ((scale : ℂ)) ^ ((α : ℂ) + s - 1) = (scale : ℂ) ^ (α : ℂ) * (scale : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ hscale']
    congr 1
    ring
  have h4 : (scale : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h hscale'
  have h5 : Complex.Gamma (α : ℂ) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos; simpa using hα
  rw [h2, h3]
  field_simp


