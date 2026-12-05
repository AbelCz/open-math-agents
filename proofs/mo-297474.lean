import OMAStatements.S_mo_297474

open MeasureTheory Set OMA.S_mo_297474
open scoped ENNReal


lemma son52_A (μ : Measure ℝ) (g : ℝ → ℝ) (hg : AEMeasurable g μ) (h0 : ∀ x, 0 ≤ g x) :
    (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (g x ^ k / k.factorial) ∂μ)
      = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  rw [← lintegral_tsum]
  · congr 1; ext x
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := h0 x; positivity)
      (Real.summable_pow_div_factorial (g x))]
    congr 1
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · intro k
    exact (((hg.pow_const k).div_const _).ennreal_ofReal)

lemma son52_B (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℝ) (hh : AEMeasurable h μ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (h x)) ∂μ < ⊤ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (h x))) ∂μ < ⊤ := by
  constructor
  · intro H
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (h x))) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (h x)) + 1) ∂μ := by
          apply lintegral_mono; intro x; beta_reduce
          rcases le_total 0 (h x) with hx | hx
          · rw [max_eq_right hx]; exact le_self_add
          · rw [max_eq_left hx, Real.exp_zero, ENNReal.ofReal_one]; exact le_add_self
      _ < ⊤ := by
          rw [lintegral_add_right _ measurable_const]
          exact ENNReal.add_lt_top.2 ⟨H, by simp⟩
  · intro H
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) H
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_max_right _ _))
lemma son52_C (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (p m : ℝ) (hp : 0 < p) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ < ⊤ := by
  have he : (fun x => m ^ f x) = fun x => Real.exp (Real.log m * f x) := by
    ext x; rw [Real.rpow_def_of_pos hm]
  have hms : AEStronglyMeasurable (fun x => m ^ f x) μ := by
    rw [he]
    exact (Real.measurable_exp.comp_aemeasurable (hf.const_mul _)).aestronglyMeasurable
  unfold MemLp
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp) ENNReal.ofReal_ne_top]
  simp only [hms, true_and, ENNReal.toReal_ofReal hp.le]
  have : ∀ x, ‖m ^ f x‖ₑ ^ p = ENNReal.ofReal (Real.exp (p * Real.log m * f x)) := by
    intro x
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hm.le _), ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg hm.le _) hp.le, ← Real.rpow_mul hm.le, Real.rpow_def_of_pos hm]
    congr 2; ring
  simp only [this]
lemma son52_D (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    MemLp g ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
  constructor
  · intro h
    refine ⟨(eLpNormEssSup g μ).toReal, ?_⟩
    have hlt : eLpNormEssSup g μ < ⊤ := by
      have := h.2
      simpa [eLpNorm_exponent_top] using this
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    have : ‖g x‖ₑ ≤ ENNReal.ofReal (eLpNormEssSup g μ).toReal := by
      rwa [ENNReal.ofReal_toReal hlt.ne]
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at this
  · rintro ⟨C, hC⟩
    exact MemLp.of_bound hg C hC

lemma son52_Z (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) (hf : AEMeasurable f μ) (m : ℝ)
    (hm : 0 < m) :
    MemLp (fun x => m ^ f x) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C := by
  have he : (fun x => m ^ f x) = fun x => Real.exp (Real.log m * f x) := by
    ext x; rw [Real.rpow_def_of_pos hm]
  have hms : AEStronglyMeasurable (fun x => m ^ f x) μ := by
    rw [he]
    exact (Real.measurable_exp.comp_aemeasurable (hf.const_mul _)).aestronglyMeasurable
  rw [son52_D μ _ hms]
  simp only [Real.rpow_def_of_pos hm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.log (max C 1), ?_⟩
    filter_upwards [hC] with x hx
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact hx.trans (le_max_left _ _)
  · rintro ⟨C, hC⟩
    refine ⟨Real.exp C, ?_⟩
    filter_upwards [hC] with x hx
    exact Real.exp_le_exp.2 hx

lemma son52_W (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) (hf : AEMeasurable f μ) :
    (∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) ⊤ μ) ↔ MemLp f ⊤ μ := by
  rw [son52_D μ _ hf.aestronglyMeasurable]
  constructor
  · intro h
    obtain ⟨C1, h1⟩ := (son52_Z μ f hf (Real.exp 1) (Real.exp_pos _)).1 (h _ (Real.exp_pos _))
    obtain ⟨C2, h2⟩ := (son52_Z μ f hf (Real.exp (-1)) (Real.exp_pos _)).1 (h _ (Real.exp_pos _))
    refine ⟨max C1 C2, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Real.log_exp] at hx1 hx2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := le_max_right C1 C2; linarith
    · have := le_max_left C1 C2; linarith
  · rintro ⟨C, hC⟩ m hm
    refine (son52_Z μ f hf m hm).2 ⟨|Real.log m| * C, ?_⟩
    filter_upwards [hC] with x hx
    calc Real.log m * f x ≤ |Real.log m * f x| := le_abs_self _
      _ = |Real.log m| * |f x| := abs_mul _ _
      _ ≤ |Real.log m| * C := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa using hx


theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b f μ hf
  have : IsFiniteMeasure μ := by
    show IsFiniteMeasure (volume.restrict (Ioo a b))
    exact ⟨by simp [Real.volume_Ioo]⟩
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun m hm => son52_Z μ f hf m hm, son52_W μ f hf⟩
  · intro m hm
    rw [son52_C μ f hf p m hp hm,
      son52_B μ _ (hf.const_mul (p * Real.log m))]
    unfold momentSeries
    rw [son52_A μ _ ?_ (fun x => le_max_left _ _)]
    exact measurable_const.aemeasurable.max (hf.const_mul (p * Real.log m))
  · constructor
    · intro H c hc
      unfold momentSeries
      rw [son52_A μ _ (hf.abs.const_mul c) (fun x => by positivity)]
      have h1 := (son52_C μ f hf p (Real.exp (c / p)) hp (Real.exp_pos _)).1 (H _ (Real.exp_pos _))
      have h2 := (son52_C μ f hf p (Real.exp (-(c / p))) hp (Real.exp_pos _)).1
        (H _ (Real.exp_pos _))
      simp only [Real.log_exp, mul_div_cancel₀ _ hp.ne', mul_neg, neg_mul, mul_div_cancel₀ c hp.ne'] at h1 h2
      have hm1 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * f x))) μ :=
        (Real.measurable_exp.comp_aemeasurable (hf.const_mul c)).ennreal_ofReal
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (c * f x)) +
              ENNReal.ofReal (Real.exp (-(c * f x)))) ∂μ := by
            apply lintegral_mono; intro x; beta_reduce
            rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
            apply ENNReal.ofReal_le_ofReal
            rcases le_total 0 (f x) with hx | hx
            · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
            · rw [abs_of_nonpos hx, mul_neg]; exact le_add_of_nonneg_left (Real.exp_pos _).le
        _ = _ + _ := lintegral_add_left' hm1 _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1, h2⟩
    · intro H m hm
      rw [son52_C μ f hf p m hp hm]
      have := H (p * |Real.log m| + 1) (by positivity)
      unfold momentSeries at this
      rw [son52_A μ _ (hf.abs.const_mul _) (fun x => by positivity)] at this
      refine lt_of_le_of_lt (lintegral_mono fun x => ?_) this
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have h1 : Real.log m * f x ≤ |Real.log m| * |f x| :=
        (le_abs_self _).trans (abs_mul _ _).le
      have := abs_nonneg (f x)
      nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
