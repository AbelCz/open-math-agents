import OMAStatements.S_mo_277956
import Mathlib

open MeasureTheory Set Filter Topology

namespace Son277956
open OMA.S_mo_277956

noncomputable def F (t : ℝ) : ℝ := Real.exp (-t) / t

lemma F_cont {x : ℝ} (hx : 0 < x) : ContinuousAt F x := by
  unfold F
  exact (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hx.ne'

lemma F_contOn : ContinuousOn F (Ioi 0) := fun _ hx => (F_cont hx).continuousWithinAt

lemma F_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ F t := by
  unfold F; positivity

lemma F_int {x : ℝ} (hx : 0 < x) : IntegrableOn F (Ioi x) := by
  have hg : IntegrableOn (fun t : ℝ => (1 / x) * Real.exp (-1 * t)) (Ioi x) :=
    (exp_neg_integrableOn_Ioi x one_pos).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · exact (F_contOn.mono (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : x < t := ht
    have htpos : 0 < t := hx.trans ht'
    rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg htpos)]
    unfold F
    have : Real.exp (-t) / t ≤ Real.exp (-t) / x :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hx ht'.le
    calc Real.exp (-t) / t ≤ Real.exp (-t) / x := this
      _ = 1 / x * Real.exp (-1 * t) := by ring_nf

lemma E1_sub {y : ℝ} (hy : 0 < y) : E1 y = E1 1 - ∫ t in (1:ℝ)..y, F t := by
  have := intervalIntegral.integral_Ioi_sub_Ioi' (F_int one_pos) (F_int hy)
  unfold E1
  simp only [F] at this ⊢
  linarith

lemma E1_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt E1 (-F y) y := by
  have hsub : uIcc 1 y ⊆ Ioi 0 := by
    intro t ht
    rcases le_total 1 y with h | h
    · rw [uIcc_of_le h] at ht; exact lt_of_lt_of_le one_pos ht.1
    · rw [uIcc_of_ge h] at ht; exact lt_of_lt_of_le hy ht.1
  have hI : IntervalIntegrable F volume 1 y := (F_contOn.mono hsub).intervalIntegrable
  have h1 : HasDerivAt (fun u => ∫ t in (1:ℝ)..u, F t) (F y) y :=
    intervalIntegral.integral_hasDerivAt_right hI
      (F_contOn.stronglyMeasurableAtFilter isOpen_Ioi y hy) (F_cont hy)
  have h2 := h1.const_sub (E1 1)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact E1_sub hz

lemma E1_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ E1 y :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => F_nonneg (hy.trans ht)

lemma E1_le {y : ℝ} (hy : 0 < y) : E1 y ≤ Real.exp (-y) / y := by
  have hg : IntegrableOn (fun t : ℝ => (1 / y) * Real.exp (-t)) (Ioi y) := by
    have := (exp_neg_integrableOn_Ioi y one_pos).const_mul (1 / y)
    simp only [neg_mul, one_mul] at this
    exact this
  have h1 : ∫ t in Ioi y, F t ≤ ∫ t in Ioi y, (1 / y) * Real.exp (-t) := by
    refine setIntegral_mono_on (F_int hy) hg measurableSet_Ioi fun t ht => ?_
    have ht' : y < t := ht
    have htpos : 0 < t := hy.trans ht'
    unfold F
    calc Real.exp (-t) / t ≤ Real.exp (-t) / y :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hy ht'.le
      _ = 1 / y * Real.exp (-t) := by ring
  have h2 : ∫ t in Ioi y, (1 / y) * Real.exp (-t) = Real.exp (-y) / y := by
    rw [integral_const_mul, integral_exp_neg_Ioi]; ring
  unfold E1
  simp only [F] at h1 ⊢
  linarith

noncomputable def g (x : ℝ) : ℝ := E1 x - Real.exp (-x)
noncomputable def h (x : ℝ) : ℝ := x * E1 x

lemma g_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt g (-F x + Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x :=
    (hasDerivAt_neg x).exp.congr_deriv (by ring)
  exact ((E1_deriv hx).sub h1).congr_deriv (by ring)

lemma h_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt h (E1 x + x * (-F x)) x := by
  have := (hasDerivAt_id' x).mul (E1_deriv hx)
  exact this.congr_deriv (by ring)

lemma h_deriv_eq {x : ℝ} (hx : 0 < x) : deriv h x = g x := by
  rw [(h_deriv hx).deriv]
  unfold g F
  field_simp
  ring

lemma g_tendsto : Tendsto g atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (-y) / y) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using this
  have h2 : Tendsto E1 atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with y hy using E1_nonneg hy
    · filter_upwards [eventually_gt_atTop 0] with y hy using E1_le hy
  have := h2.sub Real.tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at this
  exact this

lemma g_cont : ContinuousOn g (Ioi 0) := fun x hx => (g_deriv hx).continuousAt.continuousWithinAt

lemma g_neg_ge_one : ∀ x : ℝ, 1 ≤ x → g x < 0 := by
  have hmono : StrictMonoOn g (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · exact g_cont.mono fun t (ht : 1 ≤ t) => (lt_of_lt_of_le one_pos ht : (0:ℝ) < t)
    · intro z hz
      rw [interior_Ici] at hz
      have hz' : 1 < z := hz
      have hzpos : 0 < z := one_pos.trans hz'
      rw [(g_deriv hzpos).deriv]
      unfold F
      have : Real.exp (-z) / z < Real.exp (-z) :=
        div_lt_self (Real.exp_pos _) hz'
      linarith
  intro x hx
  have hle : g x < g (x + 1) := hmono hx (by simp; linarith : x + 1 ∈ Ici 1) (by linarith)
  have hle2 : g (x + 1) ≤ 0 := by
    refine ge_of_tendsto g_tendsto ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hmono.monotoneOn (by simp; linarith : x + 1 ∈ Ici 1) (by simp; linarith : y ∈ Ici 1) hy
  linarith

lemma g_anti : StrictAntiOn g (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · exact g_cont.mono fun t ht => ht.1
  · intro z hz
    rw [interior_Ioc] at hz
    have hzpos : 0 < z := hz.1
    have hz1 : z < 1 := hz.2
    rw [(g_deriv hzpos).deriv]
    unfold F
    have : Real.exp (-z) < Real.exp (-z) / z := by
      rw [lt_div_iff₀ hzpos]
      have := Real.exp_pos (-z)
      nlinarith
    linarith

lemma zero_lt_one {x₀ : ℝ} (hx : 0 < x₀) (h0 : E1 x₀ = Real.exp (-x₀)) : x₀ < 1 := by
  by_contra hc
  have := g_neg_ge_one x₀ (not_lt.1 hc)
  unfold g at this
  linarith

end Son277956

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ h0 x hx
    have h1 := Son277956.zero_lt_one hx₀ h0
    have hg0 : Son277956.g x₀ = 0 := by unfold Son277956.g; rw [h0]; ring
    have hcont : ∀ z, 0 < z → ContinuousAt Son277956.h z := fun z hz =>
      (Son277956.h_deriv hz).continuousAt
    have hE : (x * OMA.S_mo_277956.E1 x) = Son277956.h x := rfl
    have hE0 : (x₀ * OMA.S_mo_277956.E1 x₀) = Son277956.h x₀ := rfl
    rw [hE, hE0]
    rcases le_total x x₀ with hxx | hxx
    · have hmono : StrictMonoOn Son277956.h (Set.Ioc 0 x₀) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioc 0 x₀)
        · exact fun z hz => (hcont z hz.1).continuousWithinAt
        · intro z hz
          rw [interior_Ioc] at hz
          rw [Son277956.h_deriv_eq hz.1]
          have := Son277956.g_anti ⟨hz.1, (hz.2.trans h1).le⟩ ⟨hx₀, h1.le⟩ hz.2
          linarith
      exact hmono.monotoneOn ⟨hx, hxx⟩ ⟨hx₀, le_rfl⟩ hxx
    · have hanti : StrictAntiOn Son277956.h (Set.Ici x₀) := by
        apply strictAntiOn_of_deriv_neg (convex_Ici x₀)
        · exact fun z hz => (hcont z (hx₀.trans_le hz)).continuousWithinAt
        · intro z hz
          rw [interior_Ici] at hz
          have hz' : x₀ < z := hz
          have hzpos : 0 < z := hx₀.trans hz'
          rw [Son277956.h_deriv_eq hzpos]
          rcases lt_or_ge z 1 with hz1 | hz1
          · have := Son277956.g_anti ⟨hx₀, h1.le⟩ ⟨hzpos, hz1.le⟩ hz'
            linarith
          · exact Son277956.g_neg_ge_one z hz1
      exact hanti.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hxx) hxx
  · intro x₀ x₁ hx₀ hx₁ h0 h1
    have a0 := Son277956.zero_lt_one hx₀ h0
    have a1 := Son277956.zero_lt_one hx₁ h1
    have e0 : Son277956.g x₀ = 0 := by unfold Son277956.g; rw [h0]; ring
    have e1 : Son277956.g x₁ = 0 := by unfold Son277956.g; rw [h1]; ring
    exact Son277956.g_anti.injOn ⟨hx₀, a0.le⟩ ⟨hx₁, a1.le⟩ (e0.trans e1.symm)
