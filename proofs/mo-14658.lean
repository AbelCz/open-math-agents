import OMAStatements.S_mo_14658

open MeasureTheory ProbabilityTheory

lemma son49_mem (μ : Measure (ℝ × ℝ)) [IsGaussian μ] :
    MemLp (fun p : ℝ × ℝ => p.1) 2 μ ∧ MemLp (fun p : ℝ × ℝ => p.2) 2 μ :=
  ⟨IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp),
   IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)⟩

lemma son49_var (μ : Measure (ℝ × ℝ)) [IsGaussian μ] (s t : ℝ) :
    Var[fun p : ℝ × ℝ => s * p.1 + t * p.2; μ] =
      s ^ 2 * Var[fun p : ℝ × ℝ => p.1; μ] + t ^ 2 * Var[fun p : ℝ × ℝ => p.2; μ]
        + 2 * s * t * cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; μ] := by
  obtain ⟨hx, hy⟩ := son49_mem μ
  have h1 := variance_add (hx.const_mul s) (hy.const_mul t)
  have h2 : (fun p : ℝ × ℝ => s * p.1 + t * p.2) =
      (fun p : ℝ × ℝ => s * p.1) + (fun p : ℝ × ℝ => t * p.2) := rfl
  rw [h2, h1, variance_const_mul, variance_const_mul, covariance_const_mul_left,
    covariance_const_mul_right]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb h1 h2 h3
  have mean_of : ∀ f : ℝ × ℝ → ℝ, Measurable f → μ.map f = ν.map f →
      ∫ p, f p ∂μ = ∫ p, f p ∂ν := by
    intro f hf h
    have e1 := integral_map (μ := μ) (φ := f) hf.aemeasurable (f := id) aestronglyMeasurable_id
    have e2 := integral_map (μ := ν) (φ := f) hf.aemeasurable (f := id) aestronglyMeasurable_id
    rw [h] at e1
    exact e1.symm.trans e2
  have var_of : ∀ f : ℝ × ℝ → ℝ, Measurable f → μ.map f = ν.map f →
      Var[f; μ] = Var[f; ν] := by
    intro f hf h
    have e1 := variance_map (μ := μ) (X := id) (Y := f) aemeasurable_id hf.aemeasurable
    have e2 := variance_map (μ := ν) (X := id) (Y := f) aemeasurable_id hf.aemeasurable
    rw [h] at e1
    exact (e1.symm.trans e2 : _)
  have mx := mean_of _ measurable_fst h1
  have my := mean_of _ measurable_snd h2
  have vx := var_of _ measurable_fst h1
  have vy := var_of _ measurable_snd h2
  have vab := var_of _ (show Measurable (fun p : ℝ × ℝ => a * p.1 + b * p.2) by fun_prop) h3
  have hc : cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; μ] =
      cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; ν] := by
    have e1 := son49_var μ a b
    have e2 := son49_var ν a b
    rw [vab, vx, vy] at e1
    have hab : 2 * a * b ≠ 0 := by positivity
    have : (2 * a * b) * cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; μ] =
        (2 * a * b) * cov[fun p : ℝ × ℝ => p.1, fun p : ℝ × ℝ => p.2; ν] := by linarith
    exact mul_left_cancel₀ hab this
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have hL : ∀ p : ℝ × ℝ, L p = L (1, 0) * p.1 + L (0, 1) * p.2 := by
    intro p
    have : L p = L (p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ))) := by
      congr 1; ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    simp; ring
  have hLf : (L : ℝ × ℝ → ℝ) = fun p => L (1, 0) * p.1 + L (0, 1) * p.2 := funext hL
  have hmean : ∀ m : Measure (ℝ × ℝ), [IsGaussian m] →
      m[L] = L (1, 0) * ∫ p, p.1 ∂m + L (0, 1) * ∫ p, p.2 ∂m := by
    intro m _
    obtain ⟨hx, hy⟩ := son49_mem m
    have e : m[L] = ∫ p, (L (1, 0) * p.1 + L (0, 1) * p.2) ∂m :=
      integral_congr_ae (Filter.Eventually.of_forall hL)
    rw [e, integral_add (hx.integrable one_le_two |>.const_mul _) (hy.integrable one_le_two |>.const_mul _),
      integral_const_mul, integral_const_mul]
  have hv := son49_var μ (L (1, 0)) (L (0, 1))
  have hv' := son49_var ν (L (1, 0)) (L (0, 1))
  rw [integral_complex_ofReal, integral_complex_ofReal, hmean μ, hmean ν, mx, my]
  rw [← hLf] at hv hv'
  rw [hv, hv', vx, vy, hc]
