import OMAStatements.S_arxiv_2601_06715

namespace OMA.Fab

open OMA.S_arxiv_2601_06715 MeasureTheory ProbabilityTheory

lemma core (d n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (hk : k = fun y => gaussianKernel d t (y - x)) :
    (∫ sample : Fin n → EuclideanSpace ℝ (Fin d),
      ((n : ℝ)⁻¹ * ∑ i, k (sample i) - ∫ y, k y ∂μ) ^ 2
        ∂(Measure.pi fun _ : Fin n => μ)) ≤
      (∫ y, k y ∂μ) / ((n : ℝ) * gaussianNormalizer d t) := by
  have hZ : 0 < gaussianNormalizer d t := Real.rpow_pos_of_pos (by positivity) _
  have hcont : Continuous k := by
    rw [hk]
    unfold gaussianKernel
    fun_prop
  have h0 : ∀ y, 0 ≤ k y := fun y => by
    rw [hk]; exact div_nonneg (Real.exp_pos _).le hZ.le
  have hc : ∀ y, k y ≤ (gaussianNormalizer d t)⁻¹ := fun y => by
    rw [hk]
    show Real.exp _ / _ ≤ _
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.mpr hZ.le) (Real.exp_le_one_iff.mpr ?_)
    apply div_nonpos_of_nonpos_of_nonneg
    · have := sq_nonneg ‖y - x‖; linarith
    · linarith
  have hmeas : AEStronglyMeasurable k μ := hcont.aestronglyMeasurable
  have hL2 : MemLp k 2 μ := MemLp.of_bound hmeas (gaussianNormalizer d t)⁻¹
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact hc y)
  have hint : Integrable k μ := hL2.integrable (by norm_num)
  have hvar : Var[∑ i : Fin n, fun ω : Fin n → EuclideanSpace ℝ (Fin d) => k (ω i);
      Measure.pi fun _ : Fin n => μ] = ∑ i : Fin n, Var[k; μ] :=
    variance_sum_pi (X := fun _ => k) (fun _ => hL2)
  have hSapp : ∀ ω : Fin n → EuclideanSpace ℝ (Fin d),
      (∑ i : Fin n, fun ω : Fin n → EuclideanSpace ℝ (Fin d) => k (ω i)) ω = ∑ i, k (ω i) :=
    fun ω => by rw [Finset.sum_apply]
  have hint_i : ∀ i : Fin n, Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) => k (ω i))
      (Measure.pi fun _ : Fin n => μ) := fun i =>
    Integrable.of_bound (hcont.comp (continuous_apply i)).aestronglyMeasurable
      (gaussianNormalizer d t)⁻¹ (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hc _)
  have hmean_i : ∀ i : Fin n, ∫ ω : Fin n → EuclideanSpace ℝ (Fin d), k (ω i)
      ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, k y ∂μ := by
    intro i
    have mp := measurePreserving_eval (fun _ : Fin n => μ) i
    have h1 := integral_map (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval i)
      mp.measurable.aemeasurable (f := k) (by rw [mp.map_eq]; exact hmeas)
    rw [mp.map_eq] at h1
    exact h1.symm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hY : ∫ ω : Fin n → EuclideanSpace ℝ (Fin d), (n : ℝ)⁻¹ * ∑ i, k (ω i)
      ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, k y ∂μ := by
    rw [integral_const_mul, integral_finset_sum _ (fun i _ => hint_i i)]
    simp_rw [hmean_i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have haem : AEMeasurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) => (n : ℝ)⁻¹ *
      (∑ i : Fin n, fun ω : Fin n → EuclideanSpace ℝ (Fin d) => k (ω i)) ω)
      (Measure.pi fun _ : Fin n => μ) := by
    simp_rw [hSapp]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).aemeasurable
  have hvk : Var[k; μ] ≤ (gaussianNormalizer d t)⁻¹ * ∫ y, k y ∂μ := by
    refine (variance_le_expectation_sq hmeas).trans ?_
    rw [← integral_const_mul]
    refine integral_mono hL2.integrable_sq (hint.const_mul _) fun y => ?_
    show k y ^ 2 ≤ (gaussianNormalizer d t)⁻¹ * k y
    nlinarith [h0 y, hc y]
  have hvn : (0 : ℝ) ≤ Var[k; μ] := variance_nonneg _ _
  calc (∫ sample : Fin n → EuclideanSpace ℝ (Fin d),
        ((n : ℝ)⁻¹ * ∑ i, k (sample i) - ∫ y, k y ∂μ) ^ 2 ∂(Measure.pi fun _ : Fin n => μ))
      = Var[fun ω : Fin n → EuclideanSpace ℝ (Fin d) => (n : ℝ)⁻¹ *
          (∑ i : Fin n, fun ω : Fin n → EuclideanSpace ℝ (Fin d) => k (ω i)) ω;
          Measure.pi fun _ : Fin n => μ] := by
        rw [variance_eq_integral haem]
        simp_rw [hSapp, hY]
    _ = ((n : ℝ)⁻¹) ^ 2 * Var[∑ i : Fin n, fun ω : Fin n → EuclideanSpace ℝ (Fin d) => k (ω i);
          Measure.pi fun _ : Fin n => μ] := variance_const_mul _ _ _
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * Var[k; μ]) := by
        rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((gaussianNormalizer d t)⁻¹ * ∫ y, k y ∂μ)) := by
        gcongr
    _ = (∫ y, k y ∂μ) / ((n : ℝ) * gaussianNormalizer d t) := by
        field_simp

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x
  have h := OMA.Fab.core d n hn t ht μ x
    (fun y => OMA.S_arxiv_2601_06715.gaussianKernel d t (y - x)) rfl
  intro p estimate
  exact h
