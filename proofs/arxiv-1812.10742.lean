import OMAStatements.S_arxiv_1812_10742

open Filter MeasureTheory Set Topology OMA.S_arxiv_1812_10742

namespace Son68

lemma base_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 < 1 + t^2/ν := by positivity

lemma g_pos {ν : ℝ} (hν : 0 < ν) (t : ℝ) : 0 < densityKernel ν t :=
  Real.rpow_pos_of_pos (base_pos hν t) _

lemma g_cont {ν : ℝ} (hν : 0 < ν) : Continuous (densityKernel ν) := by
  unfold densityKernel
  exact Continuous.rpow_const (by fun_prop) (fun t => Or.inl (base_pos hν t).ne')

lemma g_deriv {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    HasDerivAt (densityKernel ν) (-((ν+1)*t/(ν+t^2)) * densityKernel ν t) t := by
  have hb := base_pos hν t
  have h1 : HasDerivAt (fun t:ℝ => 1 + t^2/ν) (2*t/ν) t := by
    have := ((hasDerivAt_pow 2 t).div_const ν).const_add 1
    refine this.congr_deriv ?_
    norm_num
  have := h1.rpow_const (p := -(ν+1)/2) (Or.inl hb.ne')
  refine this.congr_deriv ?_
  unfold densityKernel
  rw [Real.rpow_sub hb, Real.rpow_one]
  have : ν + t^2 = ν * (1 + t^2/ν) := by field_simp
  rw [this]
  field_simp


lemma g_le {ν : ℝ} (hν : 1 ≤ ν) {t : ℝ} (ht : 0 < t) : densityKernel ν t ≤ ν / t^2 := by
  have hν0 : 0 < ν := by linarith
  have hb := base_pos hν0 t
  have hb1 : 1 ≤ 1 + t^2/ν := by have : 0 ≤ t^2/ν := by positivity
                                 linarith
  unfold densityKernel
  have h1 : (1 + t^2/ν) ^ (1:ℝ) ≤ (1 + t^2/ν) ^ ((ν+1)/2) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  rw [Real.rpow_one] at h1
  have h2 : (1 + t^2/ν) ^ (-(ν + 1) / 2) = ((1 + t^2/ν) ^ ((ν+1)/2))⁻¹ := by
    rw [← Real.rpow_neg hb.le]; ring_nf
  rw [h2]
  have h3 : t^2/ν ≤ (1 + t^2/ν) ^ ((ν+1)/2) := by linarith
  have h4 : 0 < t^2/ν := by positivity
  calc ((1 + t^2/ν) ^ ((ν+1)/2))⁻¹ ≤ (t^2/ν)⁻¹ := inv_anti₀ h4 h3
    _ = ν / t^2 := by rw [inv_div]

lemma g_int_Ioi {ν : ℝ} (hν : 1 ≤ ν) {m : ℝ} (hm : 0 < m) : IntegrableOn (densityKernel ν) (Ioi m) := by
  have hν0 : 0 < ν := by linarith
  have h := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hm).const_mul ν
  refine Integrable.mono' h (g_cont hν0).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht' : 0 < t := hm.trans ht
  rw [Real.norm_of_nonneg (g_pos hν0 t).le]
  calc densityKernel ν t ≤ ν / t^2 := g_le hν ht'
    _ = ν * t ^ (-2:ℝ) := by
      rw [Real.rpow_neg ht'.le]; norm_cast

lemma g_int {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) : IntegrableOn (densityKernel ν) (Ioi x) := by
  have hν0 : 0 < ν := by linarith
  have h1 : IntegrableOn (densityKernel ν) (Ioi (max x 1)) :=
    g_int_Ioi hν (lt_max_of_lt_right one_pos)
  have h2 : IntegrableOn (densityKernel ν) (Icc x (max x 1)) :=
    (g_cont hν0).continuousOn.integrableOn_Icc
  refine (h2.union h1).mono_set ?_
  intro t ht
  by_cases h : t ≤ max x 1
  · exact Or.inl ⟨ht.le, h⟩
  · exact Or.inr (not_le.mp h)

end Son68
namespace Son68

noncomputable def W (ν t : ℝ) : ℝ := (ν / t + t) / (ν + 1)
noncomputable def W' (ν t : ℝ) : ℝ := (1 - ν / t^2) / (ν + 1)

lemma W_pos {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 < t) : 0 < W ν t := by
  unfold W; positivity

lemma wg_deriv {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => W ν t * densityKernel ν t) (W' ν t * densityKernel ν t - densityKernel ν t) t := by
  have hW : HasDerivAt (W ν) (W' ν t) t := by
    unfold W W'
    have h1 : HasDerivAt (fun t : ℝ => ν / t + t) (-(ν / t^2) + 1) t := by
      have := (hasDerivAt_inv ht.ne').const_mul ν
      have h2 := this.add (hasDerivAt_id t)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp; ring
      · exact Eventually.of_forall fun s => by simp [div_eq_mul_inv]
    have := h1.div_const (ν + 1)
    refine this.congr_deriv ?_
    ring
  refine (hW.mul (g_deriv hν t)).congr_deriv ?_
  unfold W
  have : ν + t^2 ≠ 0 := by positivity
  field_simp
  ring

end Son68
namespace Son68

lemma mills_id {ν : ℝ} (hν : 1 ≤ ν) {x M : ℝ} (hx : 0 < x) (hM : x ≤ M) :
    ∫ t in x..M, densityKernel ν t =
      W ν x * densityKernel ν x - W ν M * densityKernel ν M + ∫ t in x..M, W' ν t * densityKernel ν t := by
  have hν0 : 0 < ν := by linarith
  have hpos : ∀ t ∈ Set.uIcc x M, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hM] at ht
    linarith [ht.1]
  have hc1 : ContinuousOn (fun t => W' ν t * densityKernel ν t) (Set.uIcc x M) := by
    refine ContinuousOn.mul ?_ (g_cont hν0).continuousOn
    unfold W'
    refine ContinuousOn.div_const (continuousOn_const.sub (continuousOn_const.div (by fun_prop) ?_)) _
    intro t ht; have := hpos t ht; positivity
  have hi1 : IntervalIntegrable (fun t => W' ν t * densityKernel ν t) volume x M := hc1.intervalIntegrable
  have hi2 : IntervalIntegrable (densityKernel ν) volume x M := (g_cont hν0).intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => W ν t * densityKernel ν t)
    (f' := fun t => W' ν t * densityKernel ν t - densityKernel ν t) (a := x) (b := M)
    (fun t ht => wg_deriv hν0 (hpos t ht)) (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at this
  linarith


lemma wg_tendsto {ν : ℝ} (hν : 1 ≤ ν) :
    Tendsto (fun t => W ν t * densityKernel ν t) atTop (𝓝 0) := by
  have hν0 : 0 < ν := by linarith
  have hlim : Tendsto (fun t : ℝ => ν / t^3 + 1 / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ν / t^3) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mul_pos (W_pos hν0 ht) (g_pos hν0 t)).le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 := g_le hν ht
    have h3 : 0 ≤ ν / t + t := by positivity
    have e : W ν t * (ν / t^2) = (ν / (ν + 1)) * (ν / t^3 + 1 / t) := by
      unfold W; field_simp
    have h4 : ν / (ν + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h5 : 0 ≤ ν / t^3 + 1 / t := by positivity
    calc W ν t * densityKernel ν t ≤ W ν t * (ν / t^2) :=
          mul_le_mul_of_nonneg_left h1 (W_pos hν0 ht).le
      _ = (ν / (ν + 1)) * (ν / t^3 + 1 / t) := e
      _ ≤ 1 * (ν / t^3 + 1 / t) := mul_le_mul_of_nonneg_right h4 h5
      _ = _ := one_mul _

end Son68
namespace Son68

lemma I_tendsto {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) :
    Tendsto (fun M : ℝ => ∫ t in x..M, densityKernel ν t) atTop (𝓝 (kernelTail ν x)) :=
  intervalIntegral_tendsto_integral_Ioi x (g_int hν x) tendsto_id

lemma W'_le {ν : ℝ} (hν : 0 < ν) (t : ℝ) : W' ν t ≤ 1 / (ν + 1) := by
  unfold W'
  rw [div_eq_mul_one_div (1 - ν / t^2)]
  have : 0 ≤ ν / t^2 := by positivity
  have h : 0 < 1 / (ν + 1) := by positivity
  nlinarith

lemma W'_ge {ν : ℝ} (hν : 1 ≤ ν) {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) : -(1 / x^2) ≤ W' ν t := by
  have hν0 : 0 < ν := by linarith
  have ht0 : 0 < t := hx.trans_le ht
  unfold W'
  have h1 : 1 / t^2 ≤ 1 / x^2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : -(ν / t^2) / (ν + 1) ≤ (1 - ν / t^2) / (ν + 1) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h3 : -(1 / t^2) ≤ -(ν / t^2) / (ν + 1) := by
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ 1 / t^2 := by positivity
    have e : ν / t^2 = ν * (1 / t^2) := by ring
    rw [e]; nlinarith
  linarith

lemma mills_upper {ν : ℝ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 < x) :
    kernelTail ν x ≤ (ν + 1) / ν * (W ν x * densityKernel ν x) := by
  have hν0 : 0 < ν := by linarith
  have key : ∀ M, x ≤ M → ∫ t in x..M, densityKernel ν t ≤ (ν + 1) / ν * (W ν x * densityKernel ν x) := by
    intro M hM
    have hid := mills_id hν hx hM
    have hpos : ∀ t ∈ Set.uIcc x M, 0 < t := by
      intro t ht
      rw [Set.uIcc_of_le hM] at ht
      linarith [ht.1]
    have hc1 : ContinuousOn (fun t => W' ν t * densityKernel ν t) (Set.uIcc x M) := by
      refine ContinuousOn.mul ?_ (g_cont hν0).continuousOn
      unfold W'
      refine ContinuousOn.div_const (continuousOn_const.sub (continuousOn_const.div (by fun_prop) ?_)) _
      intro t ht; have := hpos t ht; positivity
    have hi1 : IntervalIntegrable (fun t => W' ν t * densityKernel ν t) volume x M := hc1.intervalIntegrable
    have hi2 : IntervalIntegrable (densityKernel ν) volume x M := (g_cont hν0).intervalIntegrable _ _
    have hle : ∫ t in x..M, W' ν t * densityKernel ν t ≤ ∫ t in x..M, 1 / (ν + 1) * densityKernel ν t :=
      intervalIntegral.integral_mono_on hM hi1 (hi2.const_mul _) fun t _ =>
        mul_le_mul_of_nonneg_right (W'_le hν0 t) (g_pos hν0 t).le
    rw [intervalIntegral.integral_const_mul] at hle
    have hWM : 0 ≤ W ν M * densityKernel ν M := (mul_pos (W_pos hν0 (hx.trans_le hM)) (g_pos hν0 M)).le
    set I := ∫ t in x..M, densityKernel ν t
    have : I * (ν / (ν + 1)) ≤ W ν x * densityKernel ν x := by
      have e : I * (ν / (ν + 1)) = I - 1 / (ν + 1) * I := by field_simp; ring
      linarith
    calc I = I * (ν / (ν + 1)) * ((ν + 1) / ν) := by field_simp
      _ ≤ W ν x * densityKernel ν x * ((ν + 1) / ν) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  exact le_of_tendsto (I_tendsto hν x) (by filter_upwards [eventually_ge_atTop x] with M hM using key M hM)

lemma mills_lower {ν : ℝ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 < x) :
    W ν x * densityKernel ν x ≤ (1 + 1 / x^2) * kernelTail ν x := by
  have hν0 : 0 < ν := by linarith
  have key : ∀ M, x ≤ M → W ν x * densityKernel ν x - W ν M * densityKernel ν M - (1 / x^2) * ∫ t in x..M, densityKernel ν t ≤ ∫ t in x..M, densityKernel ν t := by
    intro M hM
    have hid := mills_id hν hx hM
    have hpos : ∀ t ∈ Set.uIcc x M, 0 < t := by
      intro t ht
      rw [Set.uIcc_of_le hM] at ht
      linarith [ht.1]
    have hc1 : ContinuousOn (fun t => W' ν t * densityKernel ν t) (Set.uIcc x M) := by
      refine ContinuousOn.mul ?_ (g_cont hν0).continuousOn
      unfold W'
      refine ContinuousOn.div_const (continuousOn_const.sub (continuousOn_const.div (by fun_prop) ?_)) _
      intro t ht; have := hpos t ht; positivity
    have hi1 : IntervalIntegrable (fun t => W' ν t * densityKernel ν t) volume x M := hc1.intervalIntegrable
    have hi2 : IntervalIntegrable (densityKernel ν) volume x M := (g_cont hν0).intervalIntegrable _ _
    have hle : ∫ t in x..M, -(1 / x^2) * densityKernel ν t ≤ ∫ t in x..M, W' ν t * densityKernel ν t :=
      intervalIntegral.integral_mono_on hM (hi2.const_mul _) hi1 fun t ht =>
        mul_le_mul_of_nonneg_right (W'_ge hν hx ht.1) (g_pos hν0 t).le
    rw [intervalIntegral.integral_const_mul] at hle
    linarith
  have hlim : Tendsto (fun M : ℝ => W ν x * densityKernel ν x - W ν M * densityKernel ν M - (1 / x^2) * ∫ t in x..M, densityKernel ν t) atTop
      (𝓝 (W ν x * densityKernel ν x - 0 - (1 / x^2) * kernelTail ν x)) :=
    (tendsto_const_nhds.sub (wg_tendsto hν)).sub ((I_tendsto hν x).const_mul _)
  have := le_of_tendsto_of_tendsto hlim (I_tendsto hν x)
    (by filter_upwards [eventually_ge_atTop x] with M hM using key M hM)
  linarith

end Son68
namespace Son68

noncomputable def rho (ν y : ℝ) : ℝ := kernelTail ν y / (W ν y * densityKernel ν y)

lemma rho_tendsto {ν y : ℕ → ℝ} (hν : Tendsto ν atTop atTop) (hy : Tendsto y atTop atTop) :
    Tendsto (fun k => rho (ν k) (y k)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => 1 + 1 / ν k) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hν)
    simpa using this
  have h2 : Tendsto (fun k => 1 / (1 + 1 / (y k)^2)) atTop (𝓝 1) := by
    have : Tendsto (fun k => 1 / (y k)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hy)
    have := ((tendsto_const_nhds (x := (1:ℝ))).add this).inv₀ (by norm_num : (1:ℝ) + 0 ≠ 0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [hν.eventually_ge_atTop 1, hy.eventually_gt_atTop 0] with k hk hyk
    have hν0 : 0 < ν k := by linarith
    have hp : 0 < W (ν k) (y k) * densityKernel (ν k) (y k) := mul_pos (W_pos hν0 hyk) (g_pos hν0 _)
    have := mills_lower hk hyk
    unfold rho
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith
  · filter_upwards [hν.eventually_ge_atTop 1, hy.eventually_gt_atTop 0] with k hk hyk
    have hν0 : 0 < ν k := by linarith
    have hp : 0 < W (ν k) (y k) * densityKernel (ν k) (y k) := mul_pos (W_pos hν0 hyk) (g_pos hν0 _)
    have := mills_upper hk hyk
    unfold rho
    rw [div_le_iff₀ hp]
    have e : (1 + 1 / ν k) = (ν k + 1) / ν k := by field_simp
    rw [e]; exact this

end Son68
namespace Son68

lemma a_div_b {ν b : ℕ → ℝ} (hν : Tendsto ν atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => W (ν k) (b k) / b k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => 1 / (b k)^2 + 1 / ν k) atTop (𝓝 0) := by
    have h : Tendsto (fun k => 1 / (b k)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hb)
    have h' : Tendsto (fun k => 1 / ν k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hν
    simpa using h.add h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hν.eventually_ge_atTop 1, hb.eventually_gt_atTop 0] with k hk hbk
    have : 0 < ν k := by linarith
    have := W_pos this hbk
    positivity
  · filter_upwards [hν.eventually_ge_atTop 1, hb.eventually_gt_atTop 0] with k hk hbk
    have hν0 : 0 < ν k := by linarith
    have e : W (ν k) (b k) / b k = ν k / (ν k + 1) * (1 / (b k)^2) + 1 / (ν k + 1) := by
      unfold W; field_simp
    rw [e]
    have h1 : ν k / (ν k + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : 1 / (ν k + 1) ≤ 1 / ν k := one_div_le_one_div_of_le hν0 (by linarith)
    have h3 : 0 ≤ 1 / (b k)^2 := by positivity
    nlinarith

lemma Q_identity {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) (x : ℝ) :
    (ν + 1) / 2 * (((ν + (b + W ν b * x)^2) / (ν + b^2)) - 1) = x + (W ν b / b) * x^2 / 2 := by
  have : ν + b^2 ≠ 0 := by positivity
  unfold W
  field_simp
  ring

end Son68
namespace Son68

lemma ratio_tendsto {ν b : ℕ → ℝ} (hν : Tendsto ν atTop atTop) (hb : Tendsto b atTop atTop) (x : ℝ) :
    Tendsto (fun k => kernelTail (ν k) (b k + W (ν k) (b k) * x) / kernelTail (ν k) (b k))
      atTop (𝓝 (Real.exp (-x))) := by
  set y : ℕ → ℝ := fun k => b k + W (ν k) (b k) * x with hy_def
  have hab := a_div_b hν hb
  have hyb : Tendsto (fun k => y k / b k) atTop (𝓝 1) := by
    have : ∀ᶠ k in atTop, 1 + W (ν k) (b k) / b k * x = y k / b k := by
      filter_upwards [hb.eventually_gt_atTop 0] with k hk
      simp only [hy_def]; field_simp
    refine Tendsto.congr' this ?_
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hab.mul_const x)
  have hy : Tendsto y atTop atTop := by
    have := hb.atTop_mul_pos one_pos hyb
    refine this.congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0] with k hk
    field_simp
  set u : ℕ → ℝ := fun k => (ν k + (y k)^2) / (ν k + (b k)^2) with hu_def
  have hQ : Tendsto (fun k => (ν k + 1) / 2 * (u k - 1)) atTop (𝓝 x) := by
    have : ∀ᶠ k in atTop, x + (W (ν k) (b k) / b k) * x^2 / 2 = (ν k + 1) / 2 * (u k - 1) := by
      filter_upwards [hν.eventually_gt_atTop 0, hb.eventually_gt_atTop 0] with k hk hbk
      exact (Q_identity hk hbk x).symm
    refine Tendsto.congr' this ?_
    simpa using (tendsto_const_nhds (x := x)).add ((hab.mul_const (x^2)).div_const 2)
  have hν1 : Tendsto (fun k => 2 / (ν k + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hν)
  have hu1 : Tendsto (fun k => u k - 1) atTop (𝓝 0) := by
    have := hQ.mul hν1
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hν.eventually_gt_atTop 0] with k hk
    field_simp
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa using hu1.add_const 1
  have hP : Tendsto (fun k => (ν k + 1) / 2 * (u k - 1) / u k) atTop (𝓝 x) := by
    have := hQ.div hu one_ne_zero
    rw [div_one] at this
    exact this
  have hupos : ∀ᶠ k in atTop, 0 < u k := by
    have : ∀ᶠ k in atTop, 0 < u k := hu.eventually (lt_mem_nhds one_pos) |>.mono fun k hk => by linarith
    exact this
  have hL : Tendsto (fun k => (ν k + 1) / 2 * Real.log (u k)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP hQ ?_ ?_
    · filter_upwards [hupos, hν.eventually_gt_atTop 0] with k hk hνk
      have h := Real.one_sub_inv_le_log_of_pos hk
      have e : (ν k + 1) / 2 * (u k - 1) / u k = (ν k + 1) / 2 * (1 - (u k)⁻¹) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · filter_upwards [hupos, hν.eventually_gt_atTop 0] with k hk hνk
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk) (by positivity)
  have hg : Tendsto (fun k => densityKernel (ν k) (y k) / densityKernel (ν k) (b k)) atTop
      (𝓝 (Real.exp (-x))) := by
    have := (Real.continuous_exp.tendsto _).comp hL.neg
    refine this.congr' ?_
    filter_upwards [hupos, hν.eventually_gt_atTop 0, hb.eventually_gt_atTop 0] with k hk hνk hbk
    simp only [Function.comp]
    have hb1 := base_pos hνk (b k)
    have hy1 := base_pos hνk (y k)
    unfold densityKernel
    rw [← Real.div_rpow hy1.le hb1.le, Real.rpow_def_of_pos (by positivity)]
    have : (1 + y k ^ 2 / ν k) / (1 + b k ^ 2 / ν k) = u k := by
      simp only [hu_def]; field_simp
    rw [this]
    congr 1
    ring
  have hWr : Tendsto (fun k => W (ν k) (y k) / W (ν k) (b k)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun k => b k / y k) atTop (𝓝 1) := by
      simpa using hyb.inv₀ (by norm_num)
    have := hu.mul h2
    simp only [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hν.eventually_gt_atTop 0, hb.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with k hk hbk hyk
    simp only [hu_def, W]
    field_simp
  have hρ := (rho_tendsto hν hy).div (rho_tendsto hν hb) (by norm_num)
  have := hρ.mul (hWr.mul hg)
  simp only [div_one, one_mul] at this
  refine this.congr' ?_
  filter_upwards [hν.eventually_ge_atTop 1, hb.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with k hk hbk hyk
  have hν0 : 0 < ν k := by linarith
  have h1 := mul_pos (W_pos hν0 hbk) (g_pos hν0 (b k))
  have h2 := mul_pos (W_pos hν0 hyk) (g_pos hν0 (y k))
  have h3 : 0 < kernelTail (ν k) (b k) := by
    have := mills_lower hk hbk
    have : 0 < (1 + 1 / b k ^ 2) * kernelTail (ν k) (b k) := lt_of_lt_of_le h1 this
    exact pos_of_mul_pos_right this (by positivity) |> fun h => h
  have h4 : 0 < kernelTail (ν k) (y k) := by
    have := mills_lower hk hyk
    have : 0 < (1 + 1 / y k ^ 2) * kernelTail (ν k) (y k) := lt_of_lt_of_le h2 this
    exact pos_of_mul_pos_right this (by positivity) |> fun h => h
  have := W_pos hν0 hbk
  have := g_pos hν0 (b k)
  have := W_pos hν0 hyk
  have := g_pos hν0 (y k)
  simp only [rho, Pi.div_apply]
  rw [show b k + W (ν k) (b k) * x = y k from rfl]
  field_simp

end Son68
namespace Son68

lemma tail_anti {ν : ℝ} (hν : 1 ≤ ν) {x y : ℝ} (h : x ≤ y) : kernelTail ν y ≤ kernelTail ν x := by
  have hν0 : 0 < ν := by linarith
  unfold kernelTail
  exact setIntegral_mono_set (g_int hν x) (Eventually.of_forall fun t => (g_pos hν0 t).le)
    (Ioi_subset_Ioi h).eventuallyLE

lemma tail_split {ν : ℝ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 ≤ x) :
    kernelTail ν 0 = (∫ t in (0:ℝ)..x, densityKernel ν t) + kernelTail ν x := by
  have hν0 : 0 < ν := by linarith
  unfold kernelTail
  rw [intervalIntegral.integral_of_le hx, ← Set.Ioc_union_Ioi_eq_Ioi hx]
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((g_cont hν0).integrableOn_Ioc) ((g_int hν x))]

lemma g_le_one {ν : ℝ} (hν : 0 < ν) (t : ℝ) : densityKernel ν t ≤ 1 := by
  unfold densityKernel
  have : 1 ≤ 1 + t^2/ν := by have : 0 ≤ t^2/ν := by positivity
                             linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos this (by have : 0 < ν := hν
                                                      linarith)

lemma tail_pos {ν : ℝ} (hν : 1 ≤ ν) {x : ℝ} (hx : 0 < x) : 0 < kernelTail ν x := by
  have hν0 : 0 < ν := by linarith
  have h1 := mul_pos (W_pos hν0 hx) (g_pos hν0 x)
  have h2 := mills_lower hν hx
  have : 0 < (1 + 1 / x^2) * kernelTail ν x := lt_of_lt_of_le h1 h2
  exact (pos_iff_pos_of_mul_pos this).mp (by positivity)

lemma tail0_bounds {ν : ℝ} (hν : 1 ≤ ν) : 0 < kernelTail ν 0 ∧ kernelTail ν 0 ≤ 3 := by
  have hν0 : 0 < ν := by linarith
  have hsplit := tail_split hν (x := 1) zero_le_one
  have hT1 := tail_pos hν one_pos
  have hint : (∫ t in (0:ℝ)..1, densityKernel ν t) ≤ 1 := by
    have := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
      ((g_cont hν0).intervalIntegrable 0 1) (by exact intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1)
      (fun t _ => g_le_one hν0 t)
    simpa using this
  have hint0 : 0 ≤ (∫ t in (0:ℝ)..1, densityKernel ν t) :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => (g_pos hν0 t).le
  have hup := mills_upper hν one_pos
  have hW1 : W ν 1 = 1 := by unfold W; field_simp
  rw [hW1, one_mul] at hup
  have hg1 := g_le_one hν0 1
  have hr : (ν + 1) / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have : kernelTail ν 1 ≤ 2 := by
    calc kernelTail ν 1 ≤ (ν + 1) / ν * densityKernel ν 1 := hup
      _ ≤ 2 * 1 := mul_le_mul hr hg1 (g_pos hν0 1).le (by norm_num)
      _ = 2 := by norm_num
  constructor <;> linarith

end Son68
namespace Son68

lemma exists_b {ν : ℝ} (hν : 1 ≤ ν) {k : ℕ} (hk : 3 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ kernelTail ν b / (2 * kernelTail ν 0) = 1 / k := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨hT0, -⟩ := tail0_bounds hν
  have hk0 : (0:ℝ) < k := by have : (3:ℝ) ≤ k := by exact_mod_cast hk
                             linarith
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  set target := 2 * kernelTail ν 0 / k with htarget
  have htpos : 0 < target := by positivity
  have hεpos : 0 < ν / (ν + 1) * target := by positivity
  obtain ⟨M, hM1, hM2⟩ := (((wg_tendsto hν).eventually (Iio_mem_nhds hεpos)).and
    (eventually_gt_atTop 0)).exists
  have hM : 0 < M := hM2
  have hTM : kernelTail ν M ≤ target := by
    have h := mills_upper hν hM
    have : (ν + 1) / ν * (W ν M * densityKernel ν M) ≤ target := by
      have : W ν M * densityKernel ν M ≤ ν / (ν + 1) * target := le_of_lt hM1
      calc (ν + 1) / ν * (W ν M * densityKernel ν M) ≤ (ν + 1) / ν * (ν / (ν + 1) * target) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = target := by field_simp
    linarith
  set φ : ℝ → ℝ := fun x => kernelTail ν 0 - ∫ t in (0:ℝ)..x, densityKernel ν t with hφ
  have hφc : Continuous φ :=
    continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => (g_cont hν0).intervalIntegrable a b) 0)
  have hφeq : ∀ x, 0 ≤ x → φ x = kernelTail ν x := by
    intro x hx
    simp only [hφ]
    have := tail_split hν hx
    linarith
  have h0 : φ 0 = kernelTail ν 0 := hφeq 0 le_rfl
  have hmem : target ∈ Set.Icc (φ M) (φ 0) := by
    rw [hφeq M hM.le, h0]
    refine ⟨hTM, ?_⟩
    rw [htarget, div_le_iff₀ hk0]
    nlinarith
  obtain ⟨b, hb, hbφ⟩ := intermediate_value_Icc' hM.le hφc.continuousOn hmem
  have hb0 : 0 ≤ b := hb.1
  have hTb : kernelTail ν b = target := by rw [← hφeq b hb0]; exact hbφ
  refine ⟨b, ?_, ?_⟩
  · rcases hb0.eq_or_lt with h | h
    · exfalso
      rw [← h] at hTb
      have : target < kernelTail ν 0 := by
        rw [htarget, div_lt_iff₀ hk0]; nlinarith
      linarith
    · exact h
  · rw [hTb, htarget]
    field_simp

lemma g_ge {ν : ℝ} (hν : 1 ≤ ν) (B : ℝ) : Real.exp (-B^2) ≤ densityKernel ν B := by
  have hν0 : 0 < ν := by linarith
  have hb := base_pos hν0 B
  unfold densityKernel
  rw [Real.rpow_def_of_pos hb, Real.exp_le_exp]
  have h1 : Real.log (1 + B^2/ν) ≤ B^2/ν := by
    have := Real.log_le_sub_one_of_pos hb; linarith
  have h3 : (ν + 1) / 2 * (B^2/ν) ≤ B^2 := by
    rw [show (ν + 1) / 2 * (B^2/ν) = B^2 * ((ν+1)/(2*ν)) by field_simp]
    have : (ν + 1) / (2 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith [sq_nonneg B]
  have h4 : (ν + 1) / 2 * Real.log (1 + B^2/ν) ≤ (ν + 1) / 2 * (B^2/ν) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have : Real.log (1 + B ^ 2 / ν) * (-(ν + 1) / 2) = -((ν + 1) / 2 * Real.log (1 + B ^ 2 / ν)) := by ring
  rw [this]; linarith

lemma S_lower {ν : ℝ} (hν : 1 ≤ ν) {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (-B^2) / (12 * B) ≤ kernelTail ν B / (2 * kernelTail ν 0) := by
  have hν0 : 0 < ν := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨hT0, hT03⟩ := tail0_bounds hν
  have hWB : 1 / B ≤ W ν B := by
    unfold W
    rw [div_le_div_iff₀ hB0 (by linarith)]
    have : ν / B + B = (ν + B^2) / B := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hB0]
    nlinarith
  have hl := mills_lower hν hB0
  have hB2 : 1 / B^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hgB := g_ge hν B
  have hTpos := tail_pos hν hB0
  have h1 : Real.exp (-B^2) / B ≤ W ν B * densityKernel ν B := by
    rw [div_eq_mul_one_div]
    calc Real.exp (-B^2) * (1 / B) ≤ densityKernel ν B * W ν B :=
          mul_le_mul hgB hWB (by positivity) (g_pos hν0 B).le
      _ = _ := mul_comm _ _
  have h2 : Real.exp (-B^2) / B ≤ 2 * kernelTail ν B := by
    calc _ ≤ W ν B * densityKernel ν B := h1
      _ ≤ (1 + 1 / B^2) * kernelTail ν B := hl
      _ ≤ 2 * kernelTail ν B := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < Real.exp (-B^2) := Real.exp_pos _
  have e : Real.exp (-B^2) / B * B = Real.exp (-B^2) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h2 hB0.le]

end Son68
namespace Son68

lemma pow_lim {s : ℕ → ℝ} {c : ℝ} (h1 : Tendsto (fun k : ℕ => (k:ℝ) * s k) atTop (𝓝 c))
    (h0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (1 - s k)^k) atTop (𝓝 (Real.exp (-c))) := by
  have hs1 : ∀ᶠ k in atTop, s k < 1/2 := h0.eventually (Iio_mem_nhds (by norm_num))
  have hlow : Tendsto (fun k : ℕ => -((k:ℝ) * s k) / (1 - s k)) atTop (𝓝 (-c / (1-0))) :=
    (h1.neg).div (tendsto_const_nhds.sub h0) (by norm_num)
  have hup : Tendsto (fun k : ℕ => -((k:ℝ) * s k)) atTop (𝓝 (-c)) := h1.neg
  have hL : Tendsto (fun k : ℕ => (k:ℝ) * Real.log (1 - s k)) atTop (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlow) hup ?_ ?_
    · filter_upwards [hs1] with k hk
      have hpos : 0 < 1 - s k := by linarith
      have := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - (1 - s k)⁻¹ = -s k / (1 - s k) := by field_simp; ring
      rw [e] at this
      calc -((k:ℝ) * s k) / (1 - s k) = (k:ℝ) * (-s k / (1 - s k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
    · filter_upwards [hs1] with k hk
      have hpos : 0 < 1 - s k := by linarith
      have := Real.log_le_sub_one_of_pos hpos
      calc (k:ℝ) * Real.log (1 - s k) ≤ (k:ℝ) * (1 - s k - 1) :=
            mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
        _ = _ := by ring
  have := (Real.continuous_exp.tendsto _).comp hL
  refine this.congr' ?_
  filter_upwards [hs1] with k hk
  have hpos : 0 < 1 - s k := by linarith
  simp only [Function.comp]
  rw [Real.exp_nat_mul, Real.exp_log hpos]

lemma b_tendsto {ν b : ℕ → ℝ} (hν : ∀ k, 1 ≤ ν k)
    (hb : ∀ k, 3 ≤ k → kernelTail (ν k) (b k) / (2 * kernelTail (ν k) 0) = 1 / k) :
    Tendsto b atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hB' : (0:ℝ) < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hc : 0 < Real.exp (-(max B 1)^2) / (12 * max B 1) := by positivity
  have : ∀ᶠ k : ℕ in atTop, 1 / (k:ℝ) < Real.exp (-(max B 1)^2) / (12 * max B 1) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hc)
  filter_upwards [this, eventually_ge_atTop 3] with k hk hk3
  by_contra hlt
  have hlt := not_le.mp hlt
  have h1 := tail_anti (hν k) (le_of_lt (lt_of_lt_of_le hlt (le_max_left B 1)))
  have h2 := S_lower (hν k) (le_max_right B 1)
  have hT0 := (tail0_bounds (hν k)).1
  have h3 : kernelTail (ν k) (max B 1) / (2 * kernelTail (ν k) 0) ≤
      kernelTail (ν k) (b k) / (2 * kernelTail (ν k) 0) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  rw [hb k hk3] at h3
  linarith

theorem final : ∀ ν : ℕ → ℕ, (∀ k, 0 < ν k) → Tendsto ν atTop atTop →
      ∃ (location scale : ℕ → ℝ), (∀ k, 0 < scale k) ∧ ∀ x : ℝ,
        Tendsto (fun k : ℕ => studentCDF (ν k) (location k + scale k * x) ^ k)
          atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by
  intro ν hpos hlim
  have hνr : Tendsto (fun k => (ν k : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hlim
  have hν1 : ∀ k, (1:ℝ) ≤ ν k := fun k => by exact_mod_cast hpos k
  have hex : ∀ k : ℕ, ∃ b : ℝ, 0 < b ∧
      (3 ≤ k → kernelTail (ν k) b / (2 * kernelTail (ν k) 0) = 1 / k) := by
    intro k
    by_cases hk : 3 ≤ k
    · obtain ⟨b, hb, h⟩ := exists_b (hν1 k) hk
      exact ⟨b, hb, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
  choose b hb0 hbS using hex
  have hbinf : Tendsto b atTop atTop := b_tendsto (ν := fun k => (ν k : ℝ)) hν1 hbS
  refine ⟨b, fun k => W (ν k) (b k), fun k => W_pos (by linarith [hν1 k]) (hb0 k), ?_⟩
  intro x
  have hR := ratio_tendsto hνr hbinf x
  set R : ℕ → ℝ := fun k => kernelTail (ν k) (b k + W (ν k) (b k) * x) / kernelTail (ν k) (b k) with hRdef
  have hinv : Tendsto (fun k : ℕ => 1 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs0 : Tendsto (fun k : ℕ => R k * (1 / (k:ℝ))) atTop (𝓝 0) := by
    simpa using hR.mul hinv
  have hks : Tendsto (fun k : ℕ => (k:ℝ) * (R k * (1 / (k:ℝ)))) atTop (𝓝 (Real.exp (-x))) := by
    refine hR.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp
  have := pow_lim hks hs0
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk3
  have hTb := tail_pos (hν1 k) (hb0 k)
  have hT0 := (tail0_bounds (hν1 k)).1
  have h := hbS k hk3
  have e : kernelTail (ν k) (b k + W (ν k) (b k) * x) / (2 * kernelTail (ν k) 0) =
      R k * (1 / (k:ℝ)) := by
    rw [← h]
    simp only [hRdef]
    field_simp
  show (1 - R k * (1 / (k:ℝ))) ^ k = studentCDF (ν k) (b k + W (ν k) (b k) * x) ^ k
  rw [← e]
  rfl

end Son68

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10742.main := Son68.final
