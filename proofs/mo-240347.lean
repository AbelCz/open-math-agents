import OMAStatements.S_mo_240347
import Mathlib

open MeasureTheory Set
open scoped NNReal
open OMA.S_mo_240347

namespace Son18Dc

noncomputable def mu (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
noncomputable def ff (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma mu_pos {x : ℝ} (h : 0 < x) : mu x = 1 := by simp [mu, h]
lemma mu_neg {x : ℝ} (h : x < 0) : mu x = -1 := by simp [mu, h, not_lt.2 h.le]
lemma mu_zero : mu 0 = 0 := by simp [mu]

lemma mu_mono : Monotone mu := by
  intro a b hab
  unfold mu
  split_ifs <;> linarith

lemma ff_mono : Monotone ff := by
  intro a b hab
  unfold ff
  split_ifs <;> linarith

lemma loclip (g : ℝ → ℝ) (h : ∀ x y, 0 < x → 0 < y → g x = g y)
    (h' : ∀ x y, x < 0 → y < 0 → g x = g y) :
    ∃ (breaks : Finset ℝ) (L : ℝ≥0), ∀ a b : ℝ, Disjoint (Icc a b) (breaks : Set ℝ) →
      LipschitzOnWith L g (Icc a b) := by
  refine ⟨{0}, 0, fun a b hd => ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hn : ∀ z ∈ Icc a b, z ≠ 0 := fun z hz h0 =>
    (Set.disjoint_left.1 hd hz) (by simp [h0])
  have hxy : g x = g y := by
    rcases lt_or_gt_of_ne (hn x hx) with h1 | h1 <;> rcases lt_or_gt_of_ne (hn y hy) with h2 | h2
    · exact h' x y h1 h2
    · exfalso
      have : (0 : ℝ) ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hy.2]⟩
      exact hn 0 this rfl
    · exfalso
      have : (0 : ℝ) ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hx.2]⟩
      exact hn 0 this rfl
    · exact h x y h1 h2
  rw [hxy]
  simp

lemma reg_mu : Regular mu := by
  refine ⟨⟨-1, 1, fun x => ?_⟩, (mu_mono.monotoneOn _).locallyBoundedVariationOn, ?_⟩
  · unfold mu; split_ifs <;> norm_num
  · refine loclip mu (fun x y hx hy => ?_) (fun x y hx hy => ?_)
    · rw [mu_pos hx, mu_pos hy]
    · rw [mu_neg hx, mu_neg hy]

lemma reg_ff : Regular ff := by
  refine ⟨⟨0, 1, fun x => ?_⟩, (ff_mono.monotoneOn _).locallyBoundedVariationOn, ?_⟩
  · unfold ff; split_ifs <;> norm_num
  · refine loclip ff (fun x y hx hy => ?_) (fun x y hx hy => ?_)
    · simp [ff, hx, hy]
    · simp [ff, not_lt.2 hx.le, not_lt.2 hy.le]

lemma reg_zero : Regular (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨⟨0, 0, fun x => ⟨le_rfl, le_rfl⟩⟩, ((show Monotone (fun _ : ℝ => (0:ℝ)) from monotone_const).monotoneOn _).locallyBoundedVariationOn, ?_⟩
  exact loclip _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

noncomputable def om (x : ℝ) : Path := ⟨fun t => x + mu x * (t : ℝ), by fun_prop⟩

lemma om_apply (x : ℝ) (t : ℝ≥0) : om x t = x + mu x * (t : ℝ) := rfl

lemma mu_om (x u : ℝ) (hu : 0 ≤ u) : mu (x + mu x * u) = mu x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [mu_neg hx]
    have : x + -1 * u < 0 := by linarith
    rw [mu_neg this]
  · subst hx; rw [mu_zero]; simp [mu_zero]
  · rw [mu_pos hx]
    have : 0 < x + 1 * u := by linarith
    rw [mu_pos this]

lemma past_le (s : ℝ≥0) : past s ≤ (inferInstance : MeasurableSpace Path) := by
  refine iSup_le fun u => ?_
  exact Measurable.comap_le (continuous_eval_const u.1).measurable

lemma law (x : ℝ) : DiffusionLaw mu (fun _ => 0) x (Measure.dirac (om x)) := by
  classical
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Filter.Eventually, ae_dirac_eq]
    simp [om_apply]
  · intro g hg hgc s t hst A hA
    have hAm : MeasurableSet A := (past_le s) A hA
    rw [restrict_dirac' hAm]
    split_ifs
    · rw [integral_dirac]
      have hint : (∫ u in (s : ℝ)..(t : ℝ), generator mu (fun _ => 0) g ((om x) u.toNNReal)) =
          ∫ u in (s : ℝ)..(t : ℝ), mu x * deriv g (x + mu x * u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
        rw [Set.uIcc_of_le hst'] at hu
        have hu0 : 0 ≤ u := le_trans s.2 hu.1
        simp only [generator, om_apply, Real.coe_toNNReal u hu0, mu_om x u hu0]
        simp
      have hd : ∀ u ∈ Set.uIcc (s : ℝ) (t : ℝ),
          HasDerivAt (fun u : ℝ => g (x + mu x * u)) (mu x * deriv g (x + mu x * u)) u := by
        intro u _
        have h1 : HasDerivAt (fun u : ℝ => x + mu x * u) (mu x) u := by
          simpa using ((hasDerivAt_id u).const_mul (mu x)).const_add x
        have h2 := (hg.differentiable (by norm_num) (x + mu x * u)).hasDerivAt.comp u h1
        have h3 : HasDerivAt (fun u : ℝ => g (x + mu x * u)) (deriv g (x + mu x * u) * mu x) u := h2
        rw [mul_comm] at h3
        exact h3
      have hcont : Continuous (fun u : ℝ => mu x * deriv g (x + mu x * u)) := by
        have := hg.continuous_deriv (by norm_num)
        fun_prop
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
      rw [hint, this]
      simp [om_apply]
    · simp

lemma value_eq (x : ℝ) :
    value (fun x => Measure.dirac (om x)) 1 ff x = if 0 < x then 1 else 0 := by
  unfold value
  rw [integral_dirac]
  have hc : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-1 * t) * ff (om x t.toNNReal) =
      if 0 < x then Real.exp (-t) else 0 := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [om_apply, Real.coe_toNNReal t ht0.le]
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [mu_neg hx]
      have : x + -1 * t < 0 := by linarith
      have h1 : ¬ (0 < x + -1 * t) := not_lt.2 this.le
      have h2 : ¬ (0 < x) := not_lt.2 hx.le
      simp [ff, h1, h2]
      linarith
    · subst hx; simp [ff, mu_zero]
    · rw [mu_pos hx]
      have : 0 < x + 1 * t := by linarith
      have h1 : ¬ (x + t ≤ 0) := by linarith
      simp [ff, hx, h1]
  rw [setIntegral_congr_fun measurableSet_Ioi hc]
  split_ifs
  · exact integral_exp_neg_Ioi_zero
  · simp

end Son18Dc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240347.main) := by
  intro h
  have hc := h Son18Dc.mu (fun _ => 0) Son18Dc.ff (fun x => Measure.dirac (Son18Dc.om x)) 1
    Son18Dc.reg_mu Son18Dc.reg_zero Son18Dc.reg_ff Son18Dc.law one_pos
  have hv : ∀ x, value (fun x => Measure.dirac (Son18Dc.om x)) 1 Son18Dc.ff x = if 0 < x then 1 else 0 :=
    Son18Dc.value_eq
  obtain ⟨y, hy⟩ := intermediate_value_univ (-1 : ℝ) 1 hc
    (show (1 / 2 : ℝ) ∈ Icc (value (fun x => Measure.dirac (Son18Dc.om x)) 1 Son18Dc.ff (-1))
      (value (fun x => Measure.dirac (Son18Dc.om x)) 1 Son18Dc.ff 1) by
      rw [hv, hv]; norm_num)
  rw [hv] at hy
  split_ifs at hy <;> norm_num at hy
