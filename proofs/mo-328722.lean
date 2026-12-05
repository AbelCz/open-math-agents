import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set

private lemma I1 (a b : ℝ) (hab : a < b) :
    ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -Real.exp (-y))
    (f' := fun y => Real.exp (-y)) (a := a) (b := b)
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
      exact (h1.exp).neg.congr_deriv (by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]; ring

private lemma I2 (a b : ℝ) (hab : a < b) (c : ℝ) :
    ∫ y in Ioo a b, c = (b - a) * c := by
  simp [Real.volume_Ioo, hab.le, mul_comm]

private lemma finiteMeas (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by simp [Real.volume_Ioo]⟩

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  haveI := finiteMeas a b
  have hba : 0 < b - a := sub_pos.mpr hab
  have key : ∀ (f : ℝ → ℝ) (x : ℝ), (∫ y in Ioo a b, Real.exp (x - y) * f y) =
      Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * f y := by
    intro f x
    rw [← integral_const_mul]
    congr 1; ext y
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  have hexp : IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) volume := by
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (-y)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  constructor
  · rintro ⟨f, hf, h⟩ hl
    have hint : Integrable f (volume.restrict (Ioo a b)) := hf.integrable hp
    set I := ∫ y in Ioo a b, Real.exp (-y) * f y with hI
    have hae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * (Real.exp x * I) := by
      filter_upwards [h] with x hx
      rw [key f x] at hx
      linarith
    have h2 : I = (Real.exp (-a) - Real.exp (-b)) + lam * I * (b - a) := by
      have : I = ∫ y in Ioo a b, (Real.exp (-y) + lam * I) := by
        rw [hI]
        apply integral_congr_ae
        filter_upwards [hae] with y hy
        rw [hy]
        have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp (-y) * (1 + lam * (Real.exp y * I)) = Real.exp (-y) + lam * I * (Real.exp (-y) * Real.exp y) := by ring
          _ = Real.exp (-y) + lam * I := by rw [this]; ring
      refine this.trans ?_
      rw [integral_add hexp (integrableOn_const (by simp [Real.volume_Ioo])), I1 a b hab,
        I2 a b hab]
      ring
    have hlb : lam * (b - a) = 1 := by rw [hl]; field_simp
    have h3 : lam * I * (b - a) = I := by
      calc lam * I * (b - a) = I * (lam * (b - a)) := by ring
        _ = I := by rw [hlb, mul_one]
    have : Real.exp (-a) = Real.exp (-b) := by linarith
    have := Real.exp_injective this
    linarith
  · intro hl
    have hden : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hl
      field_simp
      linarith
    set I := (Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a)) with hIdef
    have hI2 : I = (Real.exp (-a) - Real.exp (-b)) + lam * I * (b - a) := by
      rw [hIdef]; field_simp; ring
    refine ⟨fun x => 1 + lam * (Real.exp x * I), ?_, ?_⟩
    · apply MemLp.of_bound (C := 1 + |lam| * (Real.exp b * |I|))
      · exact (by fun_prop : Continuous fun x : ℝ => 1 + lam * (Real.exp x * I)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall (fun x hx => ?_)
        have : Real.exp x ≤ Real.exp b := Real.exp_le_exp.mpr hx.2.le
        calc ‖1 + lam * (Real.exp x * I)‖ ≤ ‖(1:ℝ)‖ + ‖lam * (Real.exp x * I)‖ := norm_add_le _ _
          _ = 1 + |lam| * (Real.exp x * |I|) := by
              simp [abs_mul, abs_of_pos (Real.exp_pos x)]
          _ ≤ 1 + |lam| * (Real.exp b * |I|) := by gcongr
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have : (∫ y in Ioo a b, Real.exp (x - y) * (1 + lam * (Real.exp y * I))) = Real.exp x * I := by
        rw [key]
        have : (∫ y in Ioo a b, Real.exp (-y) * (1 + lam * (Real.exp y * I))) = (Real.exp (-a) - Real.exp (-b)) + lam * I * (b - a) := by
          have e : ∀ y : ℝ, Real.exp (-y) * (1 + lam * (Real.exp y * I)) = Real.exp (-y) + lam * I := by
            intro y
            have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
            calc Real.exp (-y) * (1 + lam * (Real.exp y * I)) = Real.exp (-y) + lam * I * (Real.exp (-y) * Real.exp y) := by ring
              _ = Real.exp (-y) + lam * I := by rw [this]; ring
          simp_rw [e]
          rw [integral_add hexp (integrableOn_const (by simp [Real.volume_Ioo])), I1 a b hab, I2 a b hab]
          ring
        rw [this, ← hI2]
      simp only
      rw [this]; ring
