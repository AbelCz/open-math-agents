import OMAStatements.S_mo_422484
import Mathlib

namespace Sol
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open OMA.S_mo_422484

noncomputable def G (c τ x : ℝ) : ℝ :=
  rexp (-τ * (x + 1) ^ 2) + c * rexp (-τ * x ^ 2) + rexp (-τ * (x - 1) ^ 2)

noncomputable def G1 (c τ x : ℝ) : ℝ :=
  -(2 * τ * (x + 1)) * rexp (-τ * (x + 1) ^ 2) + c * (-(2 * τ * x) * rexp (-τ * x ^ 2))
    + -(2 * τ * (x - 1)) * rexp (-τ * (x - 1) ^ 2)

noncomputable def G2 (c τ x : ℝ) : ℝ :=
  (4 * τ ^ 2 * (x + 1) ^ 2 - 2 * τ) * rexp (-τ * (x + 1) ^ 2)
    + c * ((4 * τ ^ 2 * x ^ 2 - 2 * τ) * rexp (-τ * x ^ 2))
    + (4 * τ ^ 2 * (x - 1) ^ 2 - 2 * τ) * rexp (-τ * (x - 1) ^ 2)

noncomputable def NN (c τ x : ℝ) : ℝ :=
  rexp (-τ * (x + 1) ^ 2) * (c * rexp (-τ * x ^ 2))
    + (c * rexp (-τ * x ^ 2)) * rexp (-τ * (x - 1) ^ 2)
    + 4 * (rexp (-τ * (x + 1) ^ 2) * rexp (-τ * (x - 1) ^ 2))

lemma hd0 (τ μ x : ℝ) : HasDerivAt (fun y : ℝ => rexp (-τ * (y - μ) ^ 2))
    (-(2 * τ * (x - μ)) * rexp (-τ * (x - μ) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -τ * (y - μ) ^ 2) (-(2 * τ * (x - μ))) x := by
    have h0 : HasDerivAt (fun y : ℝ => y - μ) 1 x := (hasDerivAt_id x).sub_const μ
    have h2 : HasDerivAt (fun y : ℝ => -τ * (y - μ) ^ 2)
        (-τ * (((2 : ℕ) : ℝ) * (x - μ) ^ (2 - 1) * 1)) x := (h0.pow 2).const_mul (-τ)
    convert h2 using 1
    norm_num
    ring
  have h3 : HasDerivAt (fun y : ℝ => rexp (-τ * (y - μ) ^ 2))
      (rexp (-τ * (x - μ) ^ 2) * (-(2 * τ * (x - μ)))) x := h1.exp
  convert h3 using 1
  ring

lemma hd1 (τ μ x : ℝ) : HasDerivAt (fun y : ℝ => -(2 * τ * (y - μ)) * rexp (-τ * (y - μ) ^ 2))
    ((4 * τ ^ 2 * (x - μ) ^ 2 - 2 * τ) * rexp (-τ * (x - μ) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(2 * τ * (y - μ))) (-(2 * τ)) x := by
    have h0 : HasDerivAt (fun y : ℝ => y - μ) 1 x := (hasDerivAt_id x).sub_const μ
    have h2 : HasDerivAt (fun y : ℝ => -(2 * τ * (y - μ))) (-(2 * τ * 1)) x :=
      (h0.const_mul (2 * τ)).neg
    convert h2 using 1
    ring
  have h3 : HasDerivAt (fun y : ℝ => -(2 * τ * (y - μ)) * rexp (-τ * (y - μ) ^ 2))
      (-(2 * τ) * rexp (-τ * (x - μ) ^ 2)
        + -(2 * τ * (x - μ)) * (-(2 * τ * (x - μ)) * rexp (-τ * (x - μ) ^ 2))) x :=
    h1.mul (hd0 τ μ x)
  convert h3 using 1
  ring

lemma hG (c τ x : ℝ) : HasDerivAt (G c τ) (G1 c τ x) x := by
  have a := hd0 τ (-1) x
  have b := hd0 τ 0 x
  have d := hd0 τ 1 x
  simp only [sub_neg_eq_add, sub_zero] at a b
  exact (a.add (b.const_mul c)).add d

lemma hG1 (c τ x : ℝ) : HasDerivAt (G1 c τ) (G2 c τ x) x := by
  have a := hd1 τ (-1) x
  have b := hd1 τ 0 x
  have d := hd1 τ 1 x
  simp only [sub_neg_eq_add, sub_zero] at a b
  exact (a.add (b.const_mul c)).add d

lemma G_pos {c : ℝ} (hc : 0 < c) (τ x : ℝ) : 0 < G c τ x := by
  unfold G
  positivity

lemma key_id (c τ x : ℝ) :
    G2 c τ x * G c τ x - G1 c τ x * G1 c τ x
      = -(2 * τ) * (G c τ x) ^ 2 + 4 * τ ^ 2 * NN c τ x := by
  unfold G G1 G2 NN
  ring

lemma curv_formula {K c : ℝ} (hK : 0 < K) (hc : 0 < c) (τ x u : ℝ) :
    curvature (fun y => K * G c τ y) x u
      = u ^ 2 * (2 * τ - 4 * τ ^ 2 * (NN c τ x / (G c τ x) ^ 2)) := by
  have hpos : ∀ y, 0 < G c τ y := fun y => G_pos hc τ y
  have hlog : ∀ y, HasDerivAt (fun y => Real.log (K * G c τ y)) (G1 c τ y / G c τ y) y := by
    intro y
    have h1 := ((hG c τ y).const_mul K).log (mul_pos hK (hpos y)).ne'
    convert h1 using 1
    have := (hpos y).ne'
    field_simp
  have hd : deriv (fun y => Real.log (K * G c τ y)) = fun y => G1 c τ y / G c τ y :=
    funext fun y => (hlog y).deriv
  have h2 : HasDerivAt (fun y => G1 c τ y / G c τ y)
      ((G2 c τ x * G c τ x - G1 c τ x * G1 c τ x) / (G c τ x) ^ 2) x :=
    (hG1 c τ x).div (hG c τ x) (hpos x).ne'
  have h3 : iteratedDeriv 2 (fun y => Real.log (K * G c τ y)) x
      = (G2 c τ x * G c τ x - G1 c τ x * G1 c τ x) / (G c τ x) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact h2.deriv
  unfold curvature
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h3, key_id]
  have := (hpos x).ne'
  simp only [Fin.prod_univ_two, smul_eq_mul]
  field_simp
  ring

noncomputable def c0 : ℝ := rexp (-8)
noncomputable def wt : ℝ := (2 + c0)⁻¹

lemma c0_pos : 0 < c0 := Real.exp_pos _
lemma wt_pos : 0 < wt := by unfold wt; have := c0_pos; positivity

noncomputable def pm (v : ℝ≥0) (x : ℝ) : ℝ :=
  (wt * (√(2 * π * v))⁻¹) * G c0 ((2 * (v : ℝ))⁻¹) x

lemma pm_eq (v : ℝ≥0) (x : ℝ) : pm v x
    = wt * (gaussianPDFReal (-1) v x + c0 * gaussianPDFReal 0 v x + gaussianPDFReal 1 v x) := by
  unfold pm G gaussianPDFReal
  have e1 : -(2 * (v : ℝ))⁻¹ * (x + 1) ^ 2 = -(x - -1) ^ 2 / (2 * v) := by ring
  have e2 : -(2 * (v : ℝ))⁻¹ * x ^ 2 = -(x - 0) ^ 2 / (2 * v) := by ring
  have e3 : -(2 * (v : ℝ))⁻¹ * (x - 1) ^ 2 = -(x - 1) ^ 2 / (2 * v) := by ring
  rw [e1, e2, e3]
  ring

noncomputable def nu (v : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal wt • (gaussianReal (-1) v + ENNReal.ofReal c0 • gaussianReal 0 v + gaussianReal 1 v)

lemma density_pm {v : ℝ≥0} (hv : v ≠ 0) : density volume (pm v) = nu v := by
  unfold density nu
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv]
  have hf : (fun x => ENNReal.ofReal (pm v x)) = ENNReal.ofReal wt •
      (gaussianPDF (-1) v + ENNReal.ofReal c0 • gaussianPDF 0 v + gaussianPDF 1 v) := by
    funext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pm_eq, gaussianPDF]
    have n1 := gaussianPDFReal_nonneg (-1) v x
    have n0 := gaussianPDFReal_nonneg 0 v x
    have n2 := gaussianPDFReal_nonneg 1 v x
    rw [ENNReal.ofReal_mul wt_pos.le, ENNReal.ofReal_add (by positivity [c0_pos.le]) n2,
      ENNReal.ofReal_add n1 (mul_nonneg c0_pos.le n0), ENNReal.ofReal_mul c0_pos.le]
  rw [hf, withDensity_smul _ (by fun_prop),
    withDensity_add_left (by fun_prop), withDensity_add_left (by fun_prop),
    withDensity_smul _ (by fun_prop)]

lemma nu_univ (v : ℝ≥0) : nu v Set.univ = 1 := by
  unfold nu
  simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, mul_one]
  have : (1 : ℝ≥0∞) + ENNReal.ofReal c0 + 1 = ENNReal.ofReal (2 + c0) := by
    rw [ENNReal.ofReal_add (by norm_num) c0_pos.le]
    have : ENNReal.ofReal 2 = 2 := by simp
    rw [this]
    ring
  rw [this, ← ENNReal.ofReal_mul wt_pos.le]
  unfold wt
  have := c0_pos
  rw [inv_mul_cancel₀ (by positivity)]
  simp

lemma nu_conv (v s : ℝ≥0) : nu v ∗ gaussianReal 0 s = nu (v + s) := by
  unfold nu
  rw [Measure.conv_smul_left, Measure.add_conv, Measure.add_conv, Measure.conv_smul_left,
    gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal]
  simp

lemma curv_pm {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x u : ℝ) :
    curvature (pm v) x u = u ^ 2 * (2 * (2 * (v : ℝ))⁻¹ - 4 * ((2 * (v : ℝ))⁻¹) ^ 2 *
      (NN c0 ((2 * (v : ℝ))⁻¹) x / (G c0 ((2 * (v : ℝ))⁻¹) x) ^ 2)) := by
  have h0 : 0 < 2 * π * (v : ℝ) := mul_pos (mul_pos two_pos Real.pi_pos) hv
  have hK : 0 < wt * (√(2 * π * v))⁻¹ := mul_pos wt_pos (inv_pos.mpr (Real.sqrt_pos.mpr h0))
  exact curv_formula hK c0_pos _ x u

lemma pm_pos {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x : ℝ) : 0 < pm v x := by
  have h0 : 0 < 2 * π * (v : ℝ) := mul_pos (mul_pos two_pos Real.pi_pos) hv
  have hK : 0 < wt * (√(2 * π * v))⁻¹ := mul_pos wt_pos (inv_pos.mpr (Real.sqrt_pos.mpr h0))
  exact mul_pos hK (G_pos c0_pos _ x)

lemma pm_contDiff (v : ℝ≥0) : ContDiff ℝ 2 (pm v) := by
  unfold pm G
  fun_prop

lemma tau_p : (2 * (((1 / 24 : ℝ≥0)) : ℝ))⁻¹ = 12 := by
  push_cast
  norm_num

lemma tau_q : (2 * (((1 / 24 + 1 / 48 : ℝ≥0)) : ℝ))⁻¹ = 8 := by
  push_cast
  norm_num

lemma exp_neg8_le : rexp (-8) ≤ 1 / 256 := by
  have h2 : (2 : ℝ) ≤ rexp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h8 : rexp 8 = rexp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : (256 : ℝ) ≤ rexp 8 := by
    rw [h8]
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ rexp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

lemma bound_p (x : ℝ) : NN c0 12 x ≤ 17 / 64 * (G c0 12 x) ^ 2 := by
  unfold NN G
  set A := rexp (-12 * (x + 1) ^ 2) with hA
  set E := rexp (-12 * x ^ 2) with hE
  set C := rexp (-12 * (x - 1) ^ 2) with hC
  have hApos : 0 < A := Real.exp_pos _
  have hEpos : 0 < E := Real.exp_pos _
  have hCpos : 0 < C := Real.exp_pos _
  have hBpos : 0 < c0 * E := mul_pos c0_pos hEpos
  have hAC : A * C = (c0 * E) ^ 2 * rexp (-8) := by
    rw [hA, hC, hE]
    unfold c0
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hAC2 : A * C ≤ (c0 * E) ^ 2 / 256 := by
    rw [hAC]
    have := mul_le_mul_of_nonneg_left exp_neg8_le (sq_nonneg (c0 * E))
    linarith
  nlinarith [sq_nonneg (A + C - c0 * E), mul_pos hApos hBpos, mul_pos hBpos hCpos,
    mul_pos hApos hCpos, hAC2, sq_nonneg A, sq_nonneg C]

lemma neg_p : NN c0 12 (1 / 6) / (G c0 12 (1 / 6)) ^ 2 > 1 / 24 := by
  have hG := G_pos c0_pos 12 (1 / 6)
  rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
  unfold NN G
  set A := rexp (-12 * ((1 : ℝ) / 6 + 1) ^ 2) with hA
  set C := rexp (-12 * ((1 : ℝ) / 6 - 1) ^ 2) with hC
  have hB : c0 * rexp (-12 * ((1 : ℝ) / 6) ^ 2) = C := by
    rw [hC]
    unfold c0
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [hB]
  have hApos : 0 < A := Real.exp_pos _
  have hCpos : 0 < C := Real.exp_pos _
  have hAC : A ≤ C := by
    rw [hA, hC]
    apply Real.exp_le_exp.mpr
    norm_num
  nlinarith [mul_pos hApos hCpos, mul_pos hCpos hCpos]

lemma val_q : NN c0 8 0 / (G c0 8 0) ^ 2 = 2 / 3 := by
  have hN : NN c0 8 0 = 6 * rexp (-8) ^ 2 := by
    unfold NN c0
    norm_num
    ring
  have hG : G c0 8 0 = 3 * rexp (-8) := by
    unfold G c0
    norm_num
    ring
  rw [hN, hG]
  have := (Real.exp_pos (-8)).ne'
  field_simp
  norm_num

theorem disproof_core : ¬ (type_of% @OMA.S_mo_422484.main) := by
  intro h
  have hvp : 0 < (((1 / 24 : ℝ≥0)) : ℝ) := by push_cast; norm_num
  have hvq : 0 < (((1 / 24 + 1 / 48 : ℝ≥0)) : ℝ) := by push_cast; norm_num
  have hvp' : (1 / 24 : ℝ≥0) ≠ 0 := by norm_num
  have hvq' : (1 / 24 + 1 / 48 : ℝ≥0) ≠ 0 := by
    intro h0
    rw [h0] at hvq
    simp at hvq
  have hcp : ∀ x u : ℝ, curvature (pm (1 / 24)) x u
      = u ^ 2 * (24 - 576 * (NN c0 12 x / (G c0 12 x) ^ 2)) := by
    intro x u
    rw [curv_pm hvp, tau_p]
    norm_num
  have hcq : ∀ x u : ℝ, curvature (pm (1 / 24 + 1 / 48)) x u
      = u ^ 2 * (16 - 256 * (NN c0 8 x / (G c0 8 x) ^ 2)) := by
    intro x u
    rw [curv_pm hvq, tau_q]
    norm_num
  have key := h ℝ volume (gaussianReal 0 (1 / 48)) (pm (1 / 24)) (pm (1 / 24 + 1 / 48))
    ((-129 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) inferInstance inferInstance
    integral_id_gaussianReal
    (by
      intro u hu
      rw [covarianceBilin_real_self, variance_id_gaussianReal]
      have : 0 < u ^ 2 := by positivity
      have h48 : 0 < (((1 / 48 : ℝ≥0)) : ℝ) := by push_cast; norm_num
      positivity)
    (by intro u v; simp; ring)
    ⟨1, by simp⟩
    (pm_contDiff _) (pm_pos hvp)
    ⟨by rw [density_pm hvp', nu_univ]⟩
    ⟨1 / 6, 1, by
      rw [hcp]
      have := neg_p
      nlinarith⟩
    (by
      intro x u
      rw [hcp]
      have hb := bound_p x
      have hG := G_pos c0_pos 12 x
      have hQ : NN c0 12 x / (G c0 12 x) ^ 2 ≤ 17 / 64 := by
        rw [div_le_iff₀ (by positivity)]
        exact hb
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
      nlinarith [sq_nonneg u])
    (pm_contDiff _) (pm_pos hvq)
    (by rw [density_pm hvq', density_pm hvp', nu_conv])
    0 1
  rw [hcq, val_q] at key
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul] at key
  norm_num at key

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422484.main) := by
  exact Sol.disproof_core
