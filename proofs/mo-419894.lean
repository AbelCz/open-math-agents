import OMAStatements.S_mo_419894

open Set MeasureTheory Real OMA.S_mo_419894

lemma son18_nonint (ε : ℝ) (hε : 0 < ε) :
    ¬ IntegrableOn kernel {z | ε ≤ radius z} := by
  intro hint
  have hmeasE : MeasurableSet {z : ℝ × ℝ | ε ≤ radius z} :=
    measurableSet_le measurable_const (by unfold radius; fun_prop)
  have hfin : ∫⁻ z, ({z : ℝ × ℝ | ε ≤ radius z}).indicator (fun z => ‖kernel z‖ₑ) z < ⊤ := by
    rw [lintegral_indicator hmeasE]; exact hint.2
  have hpolar := lintegral_comp_polarCoord_symm
    (({z : ℝ × ℝ | ε ≤ radius z}).indicator (fun z => ‖kernel z‖ₑ))
  rw [← hpolar] at hfin
  have hS : (Ici ε ×ˢ Ioo (-(π/4)) (π/4) : Set (ℝ × ℝ)) ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [polarCoord, mem_prod, mem_Ioi, mem_Ioo, mem_Ici] at hr hθ ⊢
    refine ⟨lt_of_lt_of_le hε hr, ?_, ?_⟩ <;> linarith [Real.pi_pos, hθ.1, hθ.2]
  have hSm : MeasurableSet (Ici ε ×ˢ Ioo (-(π/4)) (π/4) : Set (ℝ × ℝ)) :=
    measurableSet_Ici.prod measurableSet_Ioo
  have hlow : ∫⁻ p in (Ici ε ×ˢ Ioo (-(π/4)) (π/4) : Set (ℝ × ℝ)),
      ENNReal.ofReal (1 / (2 * p.1)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    refine le_trans (setLIntegral_mono' hSm ?_) (lintegral_mono_set hS)
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ici, mem_Ioo] at hr hθ
    have hr0 : 0 < r := lt_of_lt_of_le hε hr
    have hsym : polarCoord.symm (r, θ) = (r * cos θ, r * sin θ) := polarCoord_symm_apply (r, θ)
    have hrad : radius (r * cos θ, r * sin θ) = r := by
      unfold radius
      simp only
      have : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [this, Real.sqrt_sq hr0.le]
    have hcos : 1 / 2 ≤ cos θ := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
      have habs : |θ| ≤ π / 3 := abs_le.mpr ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
    simp only [hsym]
    rw [indicator_of_mem (by simp only [mem_setOf_eq, hrad]; exact hr)]
    have hk : kernel (r * cos θ, r * sin θ) = cos θ / r ^ 2 := by
      unfold kernel
      simp only [hrad]
      field_simp
    rw [hk, smul_eq_mul, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hr0.le]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    rw [show r * (cos θ / r ^ 2) = cos θ / r by field_simp]
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by apply Measurable.aemeasurable; fun_prop)] at hlow
  simp only [setLIntegral_const, Real.volume_Ioo] at hlow
  rw [lintegral_mul_const _ (by fun_prop)] at hlow
  have hc : ENNReal.ofReal (π / 4 - -(π / 4)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith [Real.pi_pos]
  have h1 : ∫⁻ r in Ici ε, ENNReal.ofReal (1 / (2 * r)) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hlow with h | h | h
    · exact h.1
    · rw [h]; exact ENNReal.zero_lt_top
    · exact absurd h hc
  have h2 : IntegrableOn (fun r : ℝ => 1 / (2 * r)) (Ici ε) := by
    refine ⟨?_, ?_⟩
    · exact (by fun_prop : Measurable fun r : ℝ => 1 / (2 * r)).aestronglyMeasurable
    · unfold HasFiniteIntegral
      refine lt_of_le_of_lt (le_of_eq ?_) h1
      refine setLIntegral_congr_fun measurableSet_Ici (fun r hr => ?_)
      have : 0 < r := lt_of_lt_of_le hε hr
      exact Real.enorm_eq_ofReal (by positivity)
  apply not_integrableOn_Ici_inv (a := ε)
  refine IntegrableOn.congr_fun (f := fun r : ℝ => 2 * (1 / (2 * r))) (Integrable.const_mul h2 2) (fun r hr => ?_) measurableSet_Ici
  have : 0 < r := lt_of_lt_of_le hε hr
  simp only
  field_simp

lemma son18_abs_le_radius (z : ℝ × ℝ) : |z.1| ≤ radius z ∧ |z.2| ≤ radius z := by
  unfold radius
  exact ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2]), Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])⟩

lemma son18_ann (ε : ℝ) (hε : 0 < ε) (R : ℝ) :
    IntegrableOn kernel {z | ε ≤ radius z ∧ radius z ≤ R} ∧
      ∫ z in {z | ε ≤ radius z ∧ radius z ≤ R}, kernel z = 0 := by
  have hkm : Measurable kernel := by unfold kernel radius; fun_prop
  have hrm : Measurable radius := by unfold radius; fun_prop
  have hAm : MeasurableSet {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} :=
    (measurableSet_le measurable_const hrm).inter (measurableSet_le hrm measurable_const)
  constructor
  · have hsub : {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} ⊆ Metric.closedBall 0 R := by
      intro z hz
      have := son18_abs_le_radius z
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      simp only [Real.norm_eq_abs]
      exact max_le (this.1.trans hz.2) (this.2.trans hz.2)
    refine Measure.integrableOn_of_bounded (M := 1 / ε ^ 2) ?_ hkm.aestronglyMeasurable ?_
    · exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)
    · refine ae_restrict_of_forall_mem hAm (fun z hz => ?_)
      have hr : 0 < radius z := lt_of_lt_of_le hε hz.1
      have h1 := (son18_abs_le_radius z).1
      unfold kernel
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < radius z ^ 3)]
      calc |z.1| / radius z ^ 3 ≤ radius z / radius z ^ 3 := by gcongr
        _ = 1 / radius z ^ 2 := by field_simp
        _ ≤ 1 / ε ^ 2 := by gcongr; exact hz.1
  · set φ : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ) with hφ
    have hmp : MeasurePreserving φ volume volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id (volume : Measure ℝ))
    have hφz : ∀ z : ℝ × ℝ, φ z = (-z.1, z.2) := fun z => rfl
    have hrad : ∀ z : ℝ × ℝ, radius (φ z) = radius z := by
      intro z; rw [hφz]; unfold radius; simp
    have hk : ∀ z : ℝ × ℝ, kernel (φ z) = - kernel z := by
      intro z; rw [hφz]; unfold kernel; rw [← hφz, hrad]; simp [hφz, neg_div]
    have hpre : φ ⁻¹' {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} = {z | ε ≤ radius z ∧ radius z ≤ R} := by
      ext z; simp [hrad]
    have := hmp.setIntegral_preimage_emb φ.measurableEmbedding kernel {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R}
    rw [hpre] at this
    simp only [hk, integral_neg] at this
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  exact ⟨fun R => son18_ann ε hε R, son18_nonint ε hε⟩
