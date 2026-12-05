import OMAStatements.S_mo_496970
import Mathlib

open MeasureTheory Complex OMA.S_mo_496970 in
theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  have hden : ∀ t : ℝ, 1 ≤ Real.exp (2 * |t|) := fun t =>
    Real.one_le_exp (by positivity)
  have hdiff : ∀ (μ ν : ProbabilityMeasure ℝ) (t : ℝ),
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    intro μ ν t
    calc _ ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
      _ = 2 := by norm_num
  have hbd : ∀ (μ ν : ProbabilityMeasure ℝ),
      BddAbove (Set.range fun t : ℝ =>
        ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) := by
    intro μ ν
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := hden t
    have h2 := hdiff μ ν t
    have hpos : (0 : ℝ) < Real.exp (2 * |t|) := Real.exp_pos _
    rw [div_le_iff₀ hpos]
    nlinarith [norm_nonneg (charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t)]
  have hle : ∀ (μ ν : ProbabilityMeasure ℝ) (t : ℝ),
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ fourierDist μ ν :=
    fun μ ν t => le_ciSup (hbd μ ν) t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    exact Real.iSup_nonneg fun t => by positivity
  · intro μ ν
    constructor
    · intro h
      have hz : ∀ t, charFun (μ : Measure ℝ) t = charFun (ν : Measure ℝ) t := by
        intro t
        have h1 := hle μ ν t
        rw [h] at h1
        have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 0 := by
          have hpos : (0 : ℝ) < Real.exp (2 * |t|) := Real.exp_pos _
          rw [div_le_iff₀ hpos] at h1
          simpa using h1
        have := norm_le_zero_iff.mp h3
        exact sub_eq_zero.mp this
      have hμ : IsProbabilityMeasure (μ : Measure ℝ) := inferInstance
      have hν : IsProbabilityMeasure (ν : Measure ℝ) := inferInstance
      exact Subtype.ext (Measure.ext_of_charFun (μ := (μ : Measure ℝ)) (ν := (ν : Measure ℝ)) (funext hz))
    · rintro rfl
      simp [fourierDist]
  · intro μ ν
    unfold fourierDist
    congr 1
    ext t
    rw [norm_sub_rev]
  · intro μ ν ξ
    unfold fourierDist
    refine ciSup_le fun t => ?_
    have h1 := hle μ ν t
    have h2 := hle ν ξ t
    unfold fourierDist at h1 h2
    calc _ ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) +
          ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
          calc _ = ‖(charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t) +
              (charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  · intro n C μ ν hn hC _ _ hb
    unfold fourierDist
    refine ciSup_le fun t => ?_
    have hf : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => Complex.exp (Complex.I * t * z)) z := by
      intro z; fun_prop
    have hK : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖Complex.exp (Complex.I * t * z)‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hzn : ‖z‖ < 2 := by simpa using hz
      have : (Complex.I * t * z).re = -(t * z.im) := by simp
      rw [this]
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : -(t * z.im) ≤ |t * z.im| := neg_le_abs _
      rw [abs_mul] at h2
      nlinarith [abs_nonneg t, abs_nonneg z.im]
    have := hb (fun z => Complex.exp (Complex.I * t * z)) (Real.exp (2 * |t|))
      (fun z _ => (hf z).differentiableWithinAt) hK
    have e1 : ∀ ρ : ProbabilityMeasure ℝ,
        ∫ x : ℝ, Complex.exp (Complex.I * t * (x : ℂ)) ∂(ρ : Measure ℝ) =
          charFun (ρ : Measure ℝ) t := by
      intro ρ
      rw [charFun_apply_real]
      congr 1; ext x; congr 1; ring
    simp only [e1] at this
    have hpos : (0 : ℝ) < Real.exp (2 * |t|) := Real.exp_pos _
    rw [div_le_iff₀ hpos]
    exact this
