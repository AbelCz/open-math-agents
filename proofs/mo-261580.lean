import OMAStatements.S_mo_261580
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology OMA.S_mo_261580
open scoped ENNReal

noncomputable def son18_p (x : ℝ) : ℝ≥0∞ :=
  (Ici (0:ℝ)).indicator (fun x => ENNReal.ofReal (Real.exp (-x))) x

lemma son18_p_meas : Measurable son18_p :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)).indicator measurableSet_Ici

lemma son18_e : expMeasure 1 = volume.withDensity son18_p := by
  unfold expMeasure gammaMeasure
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · simp [gammaPDF, gammaPDFReal, son18_p, hx]
  · simp [gammaPDF, gammaPDFReal, son18_p, hx]

lemma son18_e_prob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

noncomputable def son18_q (x : ℝ) : ℝ≥0∞ :=
  (Ici (0:ℝ)).indicator (fun x => ENNReal.ofReal (x * Real.exp (-x))) x

lemma son18_q_meas : Measurable son18_q :=
  (ENNReal.measurable_ofReal.comp
    (measurable_id.mul (Real.measurable_exp.comp measurable_neg))).indicator measurableSet_Ici

lemma son18_K (x : ℝ) : ∫⁻ s, son18_p s * son18_p (x - s) = son18_q x := by
  have hpt : ∀ s, son18_p s * son18_p (x - s) =
      (Icc (0:ℝ) x).indicator (fun _ => ENNReal.ofReal (Real.exp (-x))) s := by
    intro s
    by_cases h : s ∈ Icc (0:ℝ) x
    · have h1 : 0 ≤ s := h.1
      have h2 : 0 ≤ x - s := by linarith [h.2]
      simp only [son18_p, indicator_of_mem (show s ∈ Ici (0:ℝ) from h1),
        indicator_of_mem (show x - s ∈ Ici (0:ℝ) from h2), indicator_of_mem h]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    · rw [indicator_of_notMem h]
      simp only [Icc, mem_setOf_eq, not_and_or, not_le] at h
      rcases h with h | h
      · simp [son18_p, indicator_of_notMem (show s ∉ Ici (0:ℝ) from by simpa using h)]
      · simp [son18_p, indicator_of_notMem (show x - s ∉ Ici (0:ℝ) from by simp; linarith)]
  simp_rw [hpt]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  by_cases hx : 0 ≤ x
  · simp only [son18_q, indicator_of_mem (show x ∈ Ici (0:ℝ) from hx)]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring
  · have : x < 0 := not_le.mp hx
    simp [son18_q, indicator_of_notMem (show x ∉ Ici (0:ℝ) from by simpa using this)]
    exact Or.inr this.le

lemma son18_conv (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z : ℝ × ℝ, F (z.1 + z.2) ∂((expMeasure 1).prod (expMeasure 1)) =
      ∫⁻ x, son18_q x * F x := by
  rw [son18_e]
  have hm : Measurable (fun z : ℝ × ℝ => F (z.1 + z.2)) :=
    hF.comp (measurable_fst.add measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ s : ℝ, ∫⁻ t, F (s + t) ∂(volume.withDensity son18_p) =
      ∫⁻ x, son18_p (x - s) * F x := by
    intro s
    have hmF : Measurable (fun t : ℝ => F (s + t)) := hF.comp (measurable_const.add measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ son18_p_meas hmF]
    simp only [Pi.mul_apply]
    have := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun x => son18_p (x - s) * F x) s
    simp only [add_sub_cancel_left] at this
    rw [← this]
  simp_rw [h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ son18_p_meas]
  swap
  · exact Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ => son18_p (z.2 - z.1) * F z.2)
      ((son18_p_meas.comp (measurable_snd.sub measurable_fst)).mul (hF.comp measurable_snd))
  simp only [Pi.mul_apply]
  have h2 : ∀ s : ℝ, son18_p s * ∫⁻ x, son18_p (x - s) * F x =
      ∫⁻ x, son18_p s * (son18_p (x - s) * F x) := by
    intro s
    have hm1 : Measurable (fun x : ℝ => son18_p (x - s) * F x) :=
      (son18_p_meas.comp (measurable_id.sub measurable_const)).mul hF
    rw [lintegral_const_mul _ hm1]
  simp_rw [h2]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    exact (son18_p_meas.comp measurable_fst).mul
      ((son18_p_meas.comp (measurable_snd.sub measurable_fst)).mul (hF.comp measurable_snd))
  congr 1
  funext x
  have : ∀ s : ℝ, son18_p s * (son18_p (x - s) * F x) = (son18_p s * son18_p (x - s)) * F x := by
    intro s; ring
  simp_rw [this]
  have hm3 : Measurable (fun s : ℝ => son18_p s * son18_p (x - s)) :=
    son18_p_meas.mul (son18_p_meas.comp (measurable_const.sub measurable_id))
  rw [lintegral_mul_const _ hm3, son18_K]

noncomputable def son18_g (x : ℝ) : ℝ := x - Real.log (1 + x)

lemma son18_g_deriv (x : ℝ) (hx : -1 < x) : HasDerivAt son18_g (x / (1 + x)) x := by
  have hne : (1 + x) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := h1.log hne
  have h3 : HasDerivAt (fun y : ℝ => y - Real.log (1 + y)) (1 - 1 / (1 + x)) x :=
    (hasDerivAt_id' x).sub h2
  have : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
  rw [this]
  exact h3

lemma son18_g_pos (x : ℝ) (hx : 0 < x) : 0 < son18_g x := by
  unfold son18_g
  have := Real.log_lt_sub_one_of_pos (show 0 < 1 + x by linarith) (by linarith : (1 + x) ≠ 1)
  linarith

lemma son18_g_contOn : ContinuousOn son18_g (Ici (0:ℝ)) :=
  fun x hx => (son18_g_deriv x (by have : (0:ℝ) ≤ x := hx; linarith)).continuousAt.continuousWithinAt

lemma son18_g_mono : StrictMonoOn son18_g (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact son18_g_contOn.mono Ioi_subset_Ici_self
  · intro x hx
    rw [interior_Ioi] at hx
    have hx' : 0 < x := hx
    rw [(son18_g_deriv x (by linarith)).deriv]
    positivity

lemma son18_g_ge (x : ℝ) (hx : 0 ≤ x) : (x - 1) / 2 ≤ son18_g x := by
  unfold son18_g
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + x) / Real.exp 1 by positivity)
  rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h
  have he : (2:ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (1 + x) / Real.exp 1 ≤ (1 + x) / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) he.le
  linarith

lemma son18_g_surj (y : ℝ) (hy : 0 < y) : ∃ x, 0 < x ∧ son18_g x = y := by
  have hM : (0:ℝ) ≤ 2 * y + 1 := by linarith
  have hcont : ContinuousOn son18_g (Icc 0 (2 * y + 1)) :=
    son18_g_contOn.mono Icc_subset_Ici_self
  have h0 : son18_g 0 = 0 := by simp [son18_g]
  have h1 : y ≤ son18_g (2 * y + 1) := by
    have := son18_g_ge (2 * y + 1) hM
    linarith
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hM hcont ⟨by rw [h0]; exact hy.le, h1⟩
  refine ⟨x, ?_, hxy⟩
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, h0] at hxy; linarith
  · exact h

lemma son18_img : son18_g '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact son18_g_pos x hx
  · intro hy
    obtain ⟨x, hx, hxy⟩ := son18_g_surj y hy
    exact ⟨x, hx, hxy⟩

lemma son18_cov (H : ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x, son18_q x * H (son18_g x) = ∫⁻ y, son18_p y * H y := by
  have hq : ∫⁻ x, son18_q x * H (son18_g x) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.exp (-x)) * H (son18_g x) := by
    have : ∀ x, son18_q x * H (son18_g x) =
        (Ici (0:ℝ)).indicator (fun x => ENNReal.ofReal (x * Real.exp (-x)) * H (son18_g x)) x := by
      intro x
      unfold son18_q
      by_cases hx : x ∈ Ici (0:ℝ)
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Ici]
    exact (setLIntegral_congr Ioi_ae_eq_Ici).symm
  have hp : ∫⁻ y, son18_p y * H y = ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (-y)) * H y := by
    have : ∀ y, son18_p y * H y =
        (Ici (0:ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-y)) * H y) y := by
      intro y
      unfold son18_p
      by_cases hy : y ∈ Ici (0:ℝ)
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Ici]
    exact (setLIntegral_congr Ioi_ae_eq_Ici).symm
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun x => x / (1 + x)) measurableSet_Ioi
    (fun x hx => (son18_g_deriv x (by have : (0:ℝ) < x := hx; linarith)).hasDerivWithinAt)
    son18_g_mono.injOn (fun y => ENNReal.ofReal (Real.exp (-y)) * H y)
  rw [son18_img] at key
  rw [hq, hp, key]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : (0:ℝ) < x := hx
  have hexp : Real.exp (-son18_g x) = Real.exp (-x) * (1 + x) := by
    unfold son18_g
    rw [show -(x - Real.log (1 + x)) = -x + Real.log (1 + x) by ring, Real.exp_add,
      Real.exp_log (by linarith)]
  simp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity), hexp]
  congr 2
  field_simp

noncomputable def son18_μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

def son18_Q : Set (ℝ × ℝ) := {ω | 0 < ω.1 ∧ 0 < ω.2}

lemma son18_Q_meas : MeasurableSet son18_Q :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

lemma son18_pos_ae : ∀ᵐ s ∂(expMeasure 1), 0 < s := by
  rw [son18_e, ae_withDensity_iff son18_p_meas]
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem (volume : Measure ℝ)] with x hx hne
  have hx0 : x ∈ Ici (0:ℝ) := by
    by_contra h
    exact hne (by simp [son18_p, indicator_of_notMem h])
  have : x ≠ 0 := by simpa using hx
  exact lt_of_le_of_ne hx0 (Ne.symm this)

lemma son18_Q_ae : ∀ᵐ ω ∂son18_μ, ω ∈ son18_Q := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := expMeasure 1) (ν := expMeasure 1)).ae son18_pos_ae
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := expMeasure 1) (ν := expMeasure 1)).ae son18_pos_ae
  filter_upwards [h1, h2] with ω a b
  exact ⟨a, b⟩

instance : IsProbabilityMeasure son18_μ := by
  haveI := son18_e_prob
  unfold son18_μ
  infer_instance

open scoped Classical in
noncomputable def son18_X (ω : ℝ × ℝ) : ℝ := if ω ∈ son18_Q then ω.1 + ω.2 else 1
open scoped Classical in
noncomputable def son18_Y (ω : ℝ × ℝ) : ℝ := if ω ∈ son18_Q then ω.1 else 0
open scoped Classical in
noncomputable def son18_Y' (ω : ℝ × ℝ) : ℝ := if ω ∈ son18_Q then son18_g (ω.1 + ω.2) else 0

lemma son18_g_meas : Measurable son18_g := by
  unfold son18_g
  exact measurable_id.sub (Real.measurable_log.comp (measurable_const.add measurable_id))

lemma son18_X_meas : Measurable son18_X :=
  Measurable.ite (p := fun ω => ω ∈ son18_Q) son18_Q_meas (measurable_fst.add measurable_snd) measurable_const
lemma son18_Y_meas : Measurable son18_Y :=
  Measurable.ite (p := fun ω => ω ∈ son18_Q) son18_Q_meas measurable_fst measurable_const
lemma son18_Y'_meas : Measurable son18_Y' :=
  Measurable.ite (p := fun ω => ω ∈ son18_Q) son18_Q_meas (son18_g_meas.comp (measurable_fst.add measurable_snd)) measurable_const

lemma son18_YX : ∀ ω, son18_Y ω < son18_X ω := by
  intro ω
  by_cases h : ω ∈ son18_Q
  · simp only [son18_Y, son18_X, if_pos h]
    linarith [h.2]
  · simp [son18_Y, son18_X, if_neg h]

lemma son18_Y'X : ∀ ω, son18_Y' ω < son18_X ω := by
  intro ω
  by_cases h : ω ∈ son18_Q
  · simp only [son18_Y', son18_X, if_pos h]
    unfold son18_g
    have : 0 < Real.log (1 + (ω.1 + ω.2)) := Real.log_pos (by linarith [h.1, h.2])
    linarith
  · simp [son18_Y', son18_X, if_neg h]

lemma son18_hypo2 : hypoexp [1, 1] = son18_μ.map (fun z : ℝ × ℝ => z.1 + z.2) := by
  simp [hypoexp, son18_μ]

lemma son18_hypo1 : hypoexp [1] = expMeasure 1 := by
  simp [hypoexp]

lemma son18_law_X : son18_μ.map son18_X = hypoexp [1, 1] := by
  rw [son18_hypo2]
  apply Measure.map_congr
  filter_upwards [son18_Q_ae] with ω h
  simp [son18_X, h]

lemma son18_law_Y : son18_μ.map son18_Y = hypoexp [1] := by
  rw [son18_hypo1]
  have : son18_μ.map son18_Y = son18_μ.map Prod.fst := by
    apply Measure.map_congr
    filter_upwards [son18_Q_ae] with ω h
    simp [son18_Y, h]
  rw [this]
  haveI := son18_e_prob
  unfold son18_μ
  rw [Measure.map_fst_prod]
  simp

lemma son18_e_apply (B : Set ℝ) (hB : MeasurableSet B) :
    expMeasure 1 B = ∫⁻ y, son18_p y * B.indicator (fun _ => (1:ℝ≥0∞)) y := by
  rw [son18_e, withDensity_apply _ hB, ← lintegral_indicator hB]
  congr 1
  funext y
  by_cases hy : y ∈ B <;> simp [hy, indicator]

lemma son18_law_Y' : son18_μ.map son18_Y' = expMeasure 1 := by
  ext B hB
  rw [Measure.map_apply son18_Y'_meas hB]
  have hH : Measurable (B.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hB
  have h1 : son18_μ (son18_Y' ⁻¹' B) =
      ∫⁻ ω, (B.indicator (fun _ => (1:ℝ≥0∞))) (son18_g (ω.1 + ω.2)) ∂son18_μ := by
    rw [← lintegral_indicator_one (hB.preimage son18_Y'_meas)]
    apply lintegral_congr_ae
    filter_upwards [son18_Q_ae] with ω h
    have hY : son18_Y' ω = son18_g (ω.1 + ω.2) := by simp [son18_Y', h]
    by_cases hy : son18_g (ω.1 + ω.2) ∈ B
    · simp [indicator, mem_preimage, hY, hy]
    · simp [indicator, mem_preimage, hY, hy]
  rw [h1, son18_e_apply B hB, ← son18_cov _ hH]
  exact son18_conv (fun x => (B.indicator (fun _ => (1:ℝ≥0∞))) (son18_g x)) (hH.comp son18_g_meas)

lemma son18_c_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)

lemma son18_e_Iic : expMeasure 1 (Iic (Real.log (3 / 2))) = ENNReal.ofReal (1 / 3) := by
  haveI := son18_e_prob
  have h := cdf_eq_real (μ := expMeasure 1) (Real.log (3 / 2))
  rw [cdf_expMeasure_eq one_pos, if_pos son18_c_pos.le, one_mul, Real.exp_neg,
    Real.exp_log (by norm_num)] at h
  have h2 : (expMeasure 1).real (Iic (Real.log (3 / 2))) = 1 / 3 := by rw [← h]; norm_num
  rw [← h2, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma son18_law_D1 :
    (son18_μ.map (fun ω => son18_X ω - son18_Y ω)) (Iic (Real.log (3 / 2))) = ENNReal.ofReal (1 / 3) := by
  have hm : Measurable (fun ω => son18_X ω - son18_Y ω) := son18_X_meas.sub son18_Y_meas
  have : son18_μ.map (fun ω => son18_X ω - son18_Y ω) = son18_μ.map Prod.snd := by
    apply Measure.map_congr
    filter_upwards [son18_Q_ae] with ω h
    simp [son18_X, son18_Y, h]
  rw [this]
  haveI := son18_e_prob
  have h2 : son18_μ.map Prod.snd = expMeasure 1 := by
    unfold son18_μ
    rw [Measure.map_snd_prod]
    simp
  rw [h2, son18_e_Iic]

lemma son18_law_D2 :
    (son18_μ.map (fun ω => son18_X ω - son18_Y' ω)) (Iic (Real.log (3 / 2))) ≤ ENNReal.ofReal (1 / 4) := by
  have hm : Measurable (fun ω => son18_X ω - son18_Y' ω) := son18_X_meas.sub son18_Y'_meas
  rw [Measure.map_apply hm measurableSet_Iic]
  set H : ℝ → ℝ≥0∞ := fun x => (Iic (Real.log (3 / 2))).indicator (fun _ => (1:ℝ≥0∞)) (Real.log (1 + x)) with hHdef
  have hHm : Measurable H := by
    have : Measurable (fun x : ℝ => Real.log (1 + x)) :=
      Real.measurable_log.comp (measurable_const.add measurable_id)
    exact (measurable_const.indicator measurableSet_Iic).comp this
  have h1 : son18_μ ((fun ω => son18_X ω - son18_Y' ω) ⁻¹' Iic (Real.log (3 / 2))) =
      ∫⁻ ω, H (ω.1 + ω.2) ∂son18_μ := by
    rw [← lintegral_indicator_one (hm measurableSet_Iic)]
    apply lintegral_congr_ae
    filter_upwards [son18_Q_ae] with ω h
    have hd : son18_X ω - son18_Y' ω = Real.log (1 + (ω.1 + ω.2)) := by
      simp only [son18_X, son18_Y', if_pos h, son18_g]; ring
    by_cases hy : Real.log (1 + (ω.1 + ω.2)) ≤ Real.log (3 / 2)
    · simp [indicator, mem_preimage, hd, hHdef, hy]
    · simp [indicator, mem_preimage, hd, hHdef, hy]
  rw [h1]
  show ∫⁻ ω, H (ω.1 + ω.2) ∂((expMeasure 1).prod (expMeasure 1)) ≤ _
  rw [son18_conv H hHm]
  have hbd : ∀ x, son18_q x * H x ≤
      (Icc (0:ℝ) (1 / 2)).indicator (fun _ => ENNReal.ofReal (1 / 2)) x := by
    intro x
    by_cases hx0 : 0 ≤ x
    · by_cases hH1 : Real.log (1 + x) ≤ Real.log (3 / 2)
      · have hx : x ≤ 1 / 2 := by
          have := (Real.log_le_log_iff (by linarith) (by norm_num)).1 hH1
          linarith
        rw [indicator_of_mem (show x ∈ Icc (0:ℝ) (1 / 2) from ⟨hx0, hx⟩)]
        have hHle : H x ≤ 1 := by
          simp only [hHdef, indicator]
          split_ifs <;> simp
        calc son18_q x * H x ≤ son18_q x * 1 := by gcongr
          _ = son18_q x := mul_one _
          _ ≤ ENNReal.ofReal (1 / 2) := by
            simp only [son18_q, indicator_of_mem (show x ∈ Ici (0:ℝ) from hx0)]
            apply ENNReal.ofReal_le_ofReal
            have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            calc x * Real.exp (-x) ≤ x * 1 := by gcongr
              _ ≤ 1 / 2 := by linarith
      · have : H x = 0 := by
          simp only [hHdef]
          rw [indicator_of_notMem (show Real.log (1 + x) ∉ Iic (Real.log (3 / 2)) from hH1)]
        simp [this]
    · have : son18_q x = 0 := by
        simp [son18_q, indicator_of_notMem (show x ∉ Ici (0:ℝ) from by simpa using hx0)]
      simp [this]
  calc ∫⁻ x, son18_q x * H x ≤ ∫⁻ x, (Icc (0:ℝ) (1 / 2)).indicator (fun _ => ENNReal.ofReal (1 / 2)) x :=
        lintegral_mono hbd
    _ = ENNReal.ofReal (1 / 2) * volume (Icc (0:ℝ) (1 / 2)) := lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal (1 / 4) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro H
  have key := H [1, 1] [1] (by simp) (by simp) (by simp) (by simp) (ℝ × ℝ) son18_μ
    son18_X son18_Y son18_X son18_Y' son18_X_meas son18_Y_meas son18_X_meas son18_Y'_meas
    son18_law_X son18_law_Y son18_law_X (by rw [son18_law_Y'.trans son18_hypo1.symm])
    son18_YX son18_Y'X
  have h1 : (son18_μ.map (fun ω => son18_X ω - son18_Y ω)) (Iic (Real.log (3 / 2))) =
      (son18_μ.map (fun ω => son18_X ω - son18_Y' ω)) (Iic (Real.log (3 / 2))) := by rw [key]
  rw [son18_law_D1] at h1
  have h2 := son18_law_D2
  rw [← h1] at h2
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h2
  norm_num at this
