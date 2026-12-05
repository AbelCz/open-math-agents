import OMAStatements.S_mo_483191

open OMA.S_mo_483191 MeasureTheory Set
open scoped FourierTransform

lemma key_exp (θ : ℝ) : Complex.exp (↑(-θ) * Complex.I) + Complex.exp (↑θ * Complex.I)
    = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

lemma ft_real (f : ℝ → ℝ) (he : Function.Even f) (hint : Integrable f) (t : ℝ) :
    𝓕 (fun y => (f y : ℂ)) t = ((∫ y, f y * Real.cos (2 * Real.pi * y * t) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * t) * Complex.I) • (f v : ℂ) with hg
  have hgi : Integrable g := by
    have h1 : Integrable (fun v => (f v : ℂ)) := hint.ofReal
    have h2 : AEStronglyMeasurable (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * t) * Complex.I)) := by
      apply Continuous.aestronglyMeasurable; fun_prop
    have := h1.bdd_mul (c := 1) h2 (Filter.Eventually.of_forall fun v => by
      rw [Complex.norm_exp_ofReal_mul_I])
    simpa [hg, mul_comm] using this
  have h1 : ∫ v, g v = ∫ v, g (-v) := (integral_neg_eq_self g volume).symm
  have h2 : ∫ v, (g v + g (-v)) = ∫ v, ((2 * f v * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ) := by
    congr 1; ext v
    simp only [hg, smul_eq_mul, he v]
    have a : (-2 * Real.pi * v * t) = -(2 * Real.pi * v * t) := by ring
    have b : (-2 * Real.pi * (-v) * t) = (2 * Real.pi * v * t) := by ring
    rw [a, b, ← add_mul, key_exp]
    push_cast; ring
  have h3 : ∫ v, (g v + g (-v)) = 2 * ∫ v, g v := by
    rw [integral_add hgi (hgi.comp_neg), ← h1]; ring
  have h4 : ∫ v, ((2 * f v * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ)
      = ((2 * ∫ y, f y * Real.cos (2 * Real.pi * y * t) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, ← integral_const_mul]
    congr 2; ext v; ring
  rw [h2, h4] at h3
  have h5 : (2 : ℂ) * ∫ v, g v = 2 * ((∫ y, f y * Real.cos (2 * Real.pi * y * t) : ℝ) : ℂ) := by
    rw [← h3]; push_cast; ring
  exact mul_left_cancel₀ (by norm_num) h5

lemma inner_cos (x y : ℝ) :
    ∫ t in (0:ℝ)..x, Real.cos (2 * Real.pi * y * t) = sineKernel x y := by
  by_cases hy : y = 0
  · subst hy; simp [sineKernel]
  · have hc : (2 * Real.pi * y) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hc]
    simp [sineKernel, hy, div_eq_inv_mul]

lemma swap_lemma (f : ℝ → ℝ) (hc : Continuous f) (hint : Integrable f) (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, (∫ y, f y * Real.cos (2 * Real.pi * y * t))
      = ∫ y, f y * sineKernel x y := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) x)) := by
    constructor; simp
  have hI : Integrable (Function.uncurry fun (t y : ℝ) => f y * Real.cos (2 * Real.pi * y * t))
      ((volume.restrict (Ioc (0:ℝ) x)).prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * f p.2)
        ((volume.restrict (Ioc (0:ℝ) x)).prod volume) :=
      Integrable.mul_prod (integrable_const (1:ℝ)) hint
    refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · apply Continuous.aestronglyMeasurable
      show Continuous (fun p : ℝ × ℝ => f p.2 * Real.cos (2 * Real.pi * p.2 * p.1))
      fun_prop
    · simp only [Function.uncurry, one_mul]
      rw [norm_mul]
      calc ‖f p.2‖ * ‖Real.cos (2 * Real.pi * p.2 * p.1)‖ ≤ ‖f p.2‖ * 1 :=
            mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
              (norm_nonneg _)
        _ = ‖f p.2‖ := mul_one _
  rw [integral_integral_swap hI]
  congr 1; ext y
  rw [integral_const_mul, ← inner_cos, intervalIntegral.integral_of_le hx]

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f he hc hint hFint
  set C : ℝ → ℝ := fun t => ∫ y, f y * Real.cos (2 * Real.pi * y * t) with hC
  have hF : ∀ t, 𝓕 (fun y => (f y : ℂ)) t = (C t : ℂ) := ft_real f he hint
  have hCeven : ∀ t, C (-t) = C t := by
    intro t; simp only [hC]; congr 1; ext y
    rw [show 2 * Real.pi * y * (-t) = -(2 * Real.pi * y * t) by ring, Real.cos_neg]
  have hCint : Integrable C := by
    have := hFint.re
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [RCLike.re_to_complex, hF, Complex.ofReal_re]
  have hCf : ∫ t, C t = f 0 := by
    have hcont : Continuous (fun y => (f y : ℂ)) := Complex.continuous_ofReal.comp hc
    have h := congrFun (hcont.fourierInv_fourier_eq hint.ofReal hFint) 0
    rw [Real.fourierInv_eq'] at h
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
    simp only [hF] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hG : ∀ x, (∫ t in Iic x, C t) + ∫ t in Iic (-x), C t = f 0 := by
    intro x
    have h1 := integral_comp_neg_Iic x C
    simp only [hCeven] at h1
    rw [h1, add_comm, intervalIntegral.integral_Iic_add_Ioi hCint.integrableOn hCint.integrableOn, hCf]
  have hG0 : 2 * ∫ t in Iic (0:ℝ), C t = f 0 := by
    have := hG 0
    rw [neg_zero] at this; linarith
  have hGx : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic x, C t = f 0 / 2 + ∫ y, f y * sineKernel x y := by
    intro x hx
    have h1 := intervalIntegral.integral_Iic_sub_Iic hCint.integrableOn hCint.integrableOn
      (a := 0) (b := x)
    rw [intervalIntegral.integral_of_le hx] at h1
    have h2 := swap_lemma f hc hint x hx
    have h3 : (∫ t in Ioc 0 x, C t) = ∫ y, f y * sineKernel x y := h2
    linarith
  refine ⟨fun t => by rw [hF, Complex.ofReal_im], ?_⟩
  simp only [hF, Complex.ofReal_re]
  constructor
  · intro H x hx
    have h1 := H x
    have h2 := H (-x)
    have h3 := hG x
    have h4 := hGx x hx
    rw [abs_le]; constructor <;> linarith
  · intro H x
    rcases le_or_gt 0 x with hx | hx
    · have := hGx x hx
      have := (abs_le.mp (H x hx)).1
      linarith
    · have h1 := hGx (-x) (by linarith)
      have h2 := hG x
      have := (abs_le.mp (H (-x) (by linarith))).2
      linarith
