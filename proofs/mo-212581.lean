import OMAStatements.S_mo_212581

-- Problem: Are smooth solutions to a PDE dense in the space of $L^2$ solutions to the PDE?
-- Upstream: formal-conjectures statements/mo-212581.lean:0 (declaration OMA.S_mo_212581.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open MeasureTheory

namespace SON

noncomputable def cc : Fin (1 + 1) → ℝ → ℝ := ![fun _ => 0, fun t => t]

lemma cc_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (cc k) := by
  intro k
  fin_cases k
  · exact contDiff_const
  · exact contDiff_id

lemma sum_eq (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) :
    ∑ k : Fin (1 + 1), (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => cc k t * φ t) x
      = -(φ x + x * deriv φ x) := by
  have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
  have : HasDerivAt (fun t => t * φ t) (1 * φ x + x * deriv φ x) x :=
    (hasDerivAt_id x).mul hd.hasDerivAt
  simp only [cc]
  simp [Fin.sum_univ_two, iteratedDeriv_one, this.deriv]

lemma g_deriv (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) :
    HasDerivAt (fun t => t * φ t) (φ x + x * deriv φ x) x := by
  have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
  have h : HasDerivAt (fun t => t * φ t) (1 * φ x + x * deriv φ x) x :=
    (hasDerivAt_id' x).mul hd.hasDerivAt
  rw [one_mul] at h
  exact h

lemma cont_gd (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun x => φ x + x * deriv φ x) :=
  hφ.continuous.add (continuous_id.mul (hφ.continuous_deriv (by simp)))

noncomputable def U : ℝ → ℝ := fun x => if 0 < x then 1 else 0

lemma Uint (h : ℝ → ℝ) : ∫ x in (-1:ℝ)..1, U x * h x = ∫ x in (0:ℝ)..1, h x := by
  have : (fun x => U x * h x) = (Set.Ioi (0:ℝ)).indicator h := by
    ext x; simp only [U, Set.indicator, Set.mem_Ioi]; split_ifs <;> simp
  rw [this, intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    setIntegral_indicator measurableSet_Ioi]
  have hs : Set.Ioc (-1:ℝ) 1 ∩ Set.Ioi 0 = Set.Ioc 0 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hs]

lemma U_ker : OMA.S_mo_212581.InDistKer (-1) 1 cc U := by
  refine ⟨?_, ?_⟩
  · refine MemLp.of_bound ?_ 1 ?_
    · exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [U]; split_ifs <;> simp
  · intro φ hφ hc hs
    simp only [sum_eq φ hφ]
    have h1 : φ 1 = 0 := by
      by_contra h
      have : (1:ℝ) ∈ tsupport φ := subset_tsupport _ h
      have := hs this; simp at this
    rw [Uint (fun x => -(φ x + x * deriv φ x))]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => g_deriv φ hφ x) ((cont_gd φ hφ).intervalIntegrable _ _)]
    simp [h1]

lemma step1 (v : ℝ → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1))
    (hk : OMA.S_mo_212581.InDistKer (-1) 1 cc v) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : tsupport φ ⊆ Set.Ioo (-1) 1) :
    ∫ x in (-1:ℝ)..1, derivWithin v (Set.Icc (-1) 1) x * (x * φ x) = 0 := by
  set w := derivWithin v (Set.Icc (-1) 1) with hw
  have hwc : ContinuousOn w (Set.Icc (-1) 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  have hvc : ContinuousOn v (Set.Icc (-1) 1) := hv.continuousOn
  have hvd : ∀ x ∈ Set.Ioo (-1:ℝ) 1, HasDerivAt v (w x) x := by
    intro x hx
    have hn : Set.Icc (-1:ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hda : DifferentiableAt ℝ v x :=
      ((hv.contDiffAt hn).differentiableAt (by simp))
    have := hda.hasDerivAt
    rwa [hw, derivWithin_of_mem_nhds hn]
  have hφ0 : ∀ y, y ∉ Set.Ioo (-1:ℝ) 1 → φ y = 0 := by
    intro y hy
    by_contra h
    exact hy (hs (subset_tsupport _ h))
  have hφ1 := hφ0 1 (by simp)
  have hφm := hφ0 (-1) (by simp)
  have hgc := cont_gd φ hφ
  have hxφ : Continuous (fun x => x * φ x) := continuous_id.mul hφ.continuous
  have hI1 : IntervalIntegrable (fun x => w x * (x * φ x)) volume (-1) 1 :=
    (hwc.mul hxφ.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hI2 : IntervalIntegrable (fun x => v x * (φ x + x * deriv φ x)) volume (-1) 1 :=
    (hvc.mul hgc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (a := (-1:ℝ)) (b := 1)
    (f := fun x => v x * (x * φ x)) (f' := fun x => w x * (x * φ x) + v x * (φ x + x * deriv φ x))
    (by norm_num) (hvc.mul hxφ.continuousOn)
    (fun x hx => ((hvd x hx).mul (g_deriv φ hφ x)).hasDerivWithinAt) (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2] at key
  simp only [hφ1, hφm, mul_zero, sub_zero] at key
  have h2 : ∫ x in (-1:ℝ)..1, v x * (φ x + x * deriv φ x) = 0 := by
    have hc : HasCompactSupport φ :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (hs.trans Set.Ioo_subset_Icc_self)
    have := hk.2 φ hφ hc hs
    simp only [sum_eq φ hφ] at this
    have e : ∀ x, v x * -(φ x + x * deriv φ x) = -(v x * (φ x + x * deriv φ x)) := fun x => by ring
    simp only [e, intervalIntegral.integral_neg, neg_eq_zero] at this
    exact this
  linarith

lemma v_const (v : ℝ → ℝ) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Icc (-1) 1))
    (hk : OMA.S_mo_212581.InDistKer (-1) 1 cc v) : ∀ x ∈ Set.Icc (-1:ℝ) 1, v x = v 0 := by
  set w := derivWithin v (Set.Icc (-1) 1) with hw
  have hwc : ContinuousOn w (Set.Icc (-1) 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  have hvc : ContinuousOn v (Set.Icc (-1) 1) := hv.continuousOn
  have hvd : ∀ x ∈ Set.Ioo (-1:ℝ) 1, HasDerivAt v (w x) x := by
    intro x hx
    have hn : Set.Icc (-1:ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hda : DifferentiableAt ℝ v x :=
      ((hv.contDiffAt hn).differentiableAt (by simp))
    have := hda.hasDerivAt
    rwa [hw, derivWithin_of_mem_nhds hn]
  -- x * w x = 0 on Ioo
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo (-1:ℝ) 1 → (fun x => x * w x) x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Set.Ioo (-1:ℝ) 1) isOpen_Ioo
      (((continuous_id.continuousOn.mul (hwc.mono Set.Ioo_subset_Icc_self))).locallyIntegrableOn
        measurableSet_Ioo) ?_
    intro g hg hgc hgs
    have h1 := step1 v hv hk g hg hgs
    have hz : ∀ x, x ∉ Set.Ioc (-1:ℝ) 1 → g x • (x * w x) = 0 := by
      intro x hx
      have : g x = 0 := by
        by_contra h
        have := hgs (subset_tsupport _ h)
        exact hx ⟨this.1, this.2.le⟩
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [← h1]
    congr 1
    ext x
    simp only [smul_eq_mul]; ring
  have hEq : Set.EqOn (fun x => x * w x) 0 (Set.Ioo (-1:ℝ) 1) := by
    have hae2 : (fun x => x * w x) =ᵐ[volume.restrict (Set.Ioo (-1:ℝ) 1)] (0 : ℝ → ℝ) :=
      (ae_restrict_iff' measurableSet_Ioo).2 (hae.mono fun x hx hxm => hx hxm)
    exact Measure.eqOn_open_of_ae_eq hae2 isOpen_Ioo
      (continuous_id.continuousOn.mul (hwc.mono Set.Ioo_subset_Icc_self)) continuousOn_const
  have hw0 : ∀ x ∈ Set.Ioo (-1:ℝ) 1, w x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have h : ∀ᶠ y in nhdsWithin (0:ℝ) {0}ᶜ, w y = 0 := by
        have hn : Set.Ioo (-1:ℝ) 1 ∈ nhds (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with y hy hy2
        have := hEq hy2
        simp only [Pi.zero_apply] at this
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hy
        · exact h
      have hcont : ContinuousAt w 0 :=
        (hwc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (h.mono fun y hy => hy.symm))
    · have := hEq hx
      simp only [Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left hx0
  intro x hx
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨c, hc, hc2⟩ := exists_deriv_eq_slope v h (hvc.mono (Set.Icc_subset_Icc hx.1 (by norm_num)))
      (fun y hy => (hvd y ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩).differentiableAt.differentiableWithinAt)
    have hcI : c ∈ Set.Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1, hx.1], by linarith [hc.2]⟩
    rw [(hvd c hcI).deriv, hw0 c hcI] at hc2
    have : v 0 - v x = 0 := by
      have h0 : (0:ℝ) - x ≠ 0 := by linarith
      field_simp at hc2; linarith
    linarith
  · rw [h]
  · obtain ⟨c, hc, hc2⟩ := exists_deriv_eq_slope v h (hvc.mono (Set.Icc_subset_Icc (by norm_num) hx.2))
      (fun y hy => (hvd y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩).differentiableAt.differentiableWithinAt)
    have hcI : c ∈ Set.Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2, hx.2]⟩
    rw [(hvd c hcI).deriv, hw0 c hcI] at hc2
    have : v x - v 0 = 0 := by
      have h0 : x - (0:ℝ) ≠ 0 := by linarith
      field_simp at hc2; linarith
    linarith


end SON

open SON in
theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro H
  obtain ⟨v, hv, hk, hlt⟩ := H (-1) 1 (by norm_num) 1 cc cc_smooth U U_ker (1/2) (by norm_num)
  have hc := v_const v hv hk
  set c := v 0
  have hUi : IntervalIntegrable U volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have := U_ker.1.integrable one_le_two
    exact this
  have e : ∫ x in (-1:ℝ)..1, (U x - v x) ^ 2 = ∫ x in (-1:ℝ)..1, (c ^ 2 + U x * (1 - 2 * c)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [hc x hx, U]
    split_ifs <;> ring
  rw [e, intervalIntegral.integral_add intervalIntegrable_const (hUi.mul_const _),
    Uint (fun _ => 1 - 2 * c)] at hlt
  simp at hlt
  nlinarith [sq_nonneg (c - 1/2)]
