import OMAStatements.S_mo_363061
import Mathlib

-- Problem: Subharmonic functions with reasonably non absolute continuous laplacian
-- Upstream: formal-conjectures statements/mo-363061.lean:0 (declaration OMA.S_mo_363061.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Witness: pushforward of Lebesgue measure on [0,1) under the strictly increasing map
-- phi(x) = sum_j 4^(-j) exp(-4^j) floor(2^j x). Points sharing a level-k dyadic interval have
-- images within 2 exp(-4^(k+1)), so the logarithmic potential is infinite at every image point.
open MeasureTheory Set
open scoped ENNReal

namespace OMA
noncomputable def fabE (j : ℕ) : ℝ := (1/4:ℝ)^j * Real.exp (-(4:ℝ)^j)

noncomputable def fabT (x : ℝ) (j : ℕ) : ℝ := fabE j * (⌊(2:ℝ)^j * x⌋₊ : ℝ)

noncomputable def fabPhi (x : ℝ) : ℝ := ∑' j, fabT x j

lemma fabE_pos (j : ℕ) : 0 < fabE j := by unfold fabE; positivity

lemma fabT_nonneg (x : ℝ) (j : ℕ) : 0 ≤ fabT x j := by
  unfold fabT; exact mul_nonneg (fabE_pos j).le (Nat.cast_nonneg _)

lemma fab_floor_le (a : ℝ) : (⌊a⌋₊ : ℝ) ≤ |a| := by
  rcases le_or_gt 0 a with h | h
  · exact (Nat.floor_le h).trans (le_abs_self a)
  · rw [Nat.floor_of_nonpos h.le]; simp

lemma fabT_le (x : ℝ) (j : ℕ) : fabT x j ≤ (1/2:ℝ)^j * |x| := by
  unfold fabT fabE
  have h1 : (⌊(2:ℝ)^j * x⌋₊ : ℝ) ≤ (2:ℝ)^j * |x| := by
    refine (fab_floor_le _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j)]
  have h2 : Real.exp (-(4:ℝ)^j) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0:ℝ) < 4^j := by positivity
    linarith)
  have h3 : (1/4:ℝ)^j * (2:ℝ)^j = (1/2:ℝ)^j := by
    rw [← mul_pow]; norm_num
  calc (1/4:ℝ)^j * Real.exp (-(4:ℝ)^j) * (⌊(2:ℝ)^j * x⌋₊ : ℝ)
      ≤ (1/4:ℝ)^j * 1 * ((2:ℝ)^j * |x|) := by gcongr
    _ = (1/2:ℝ)^j * |x| := by rw [mul_one, ← mul_assoc, h3]

lemma fab_summable (x : ℝ) : Summable (fabT x) :=
  Summable.of_nonneg_of_le (fabT_nonneg x) (fabT_le x)
    (summable_geometric_two.mul_right |x|)

lemma fabPhi_mono : Monotone fabPhi := by
  intro x y hxy
  unfold fabPhi
  refine (fab_summable x).tsum_le_tsum (fun j => ?_) (fab_summable y)
  unfold fabT
  refine mul_le_mul_of_nonneg_left ?_ (fabE_pos j).le
  exact Nat.cast_le.mpr (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hxy (by positivity)))

lemma fabPhi_nonneg (x : ℝ) : 0 ≤ fabPhi x := tsum_nonneg (fabT_nonneg x)

lemma fabPhi_strict (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) : fabPhi x < fabPhi y := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (y - x)) (one_lt_two : (1:ℝ) < 2)
  have hd : 0 < y - x := by linarith
  have h1 : 1 < (2:ℝ)^j * (y - x) := by
    rw [div_lt_iff₀ hd] at hj; exact hj
  have hfl : ⌊(2:ℝ)^j * x⌋₊ < ⌊(2:ℝ)^j * y⌋₊ := by
    have h0 : (0:ℝ) ≤ 2^j * x := by positivity
    have : ⌊(2:ℝ)^j * x⌋₊ + 1 ≤ ⌊(2:ℝ)^j * y⌋₊ := by
      apply Nat.le_floor
      push_cast
      have := Nat.floor_le h0
      nlinarith
    omega
  unfold fabPhi
  refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ (fab_summable x) (fab_summable y)
  · unfold fabT
    refine mul_le_mul_of_nonneg_left ?_ (fabE_pos i).le
    exact Nat.cast_le.mpr (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hxy.le (by positivity)))
  · unfold fabT
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hfl) (fabE_pos j)

lemma fab_floor_ge (x y : ℝ) (j k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hjk : j ≤ k)
    (h : ⌊(2:ℝ)^k * x⌋₊ = ⌊(2:ℝ)^k * y⌋₊) : ⌊(2:ℝ)^j * y⌋₊ ≤ ⌊(2:ℝ)^j * x⌋₊ := by
  by_contra hlt
  push Not at hlt
  have h1 : (2:ℝ)^j * x < (⌊(2:ℝ)^j * y⌋₊ : ℝ) := (Nat.floor_lt (by positivity)).mp hlt
  have h2 : (⌊(2:ℝ)^j * y⌋₊ : ℝ) ≤ (2:ℝ)^j * y := Nat.floor_le (by positivity)
  have hp : (2:ℝ)^k = 2^(k-j) * 2^j := by rw [← pow_add]; congr 1; omega
  have hpos : (0:ℝ) < 2^(k-j) := by positivity
  have h3 : (2:ℝ)^k * x < ((⌊(2:ℝ)^j * y⌋₊ * 2^(k-j) : ℕ) : ℝ) := by
    push_cast; rw [hp]; nlinarith
  have h4 : ((⌊(2:ℝ)^j * y⌋₊ * 2^(k-j) : ℕ) : ℝ) ≤ (2:ℝ)^k * y := by
    push_cast; rw [hp]; nlinarith
  have h5 := (Nat.floor_lt (by positivity)).mpr h3
  have h6 := Nat.le_floor h4
  omega

lemma fab_flat (x y : ℝ) (k : ℕ) (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (h : ⌊(2:ℝ)^k * x⌋₊ = ⌊(2:ℝ)^k * y⌋₊) :
    |fabPhi x - fabPhi y| ≤ 2 * Real.exp (-(4:ℝ)^(k+1)) := by
  set c : ℝ := Real.exp (-(4:ℝ)^(k+1)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hsum : HasSum (fun j : ℕ => c * (1/2:ℝ)^j) (c * 2) := hasSum_geometric_two.mul_left c
  have hb : ∀ j, ‖fabT x j - fabT y j‖ ≤ c * (1/2:ℝ)^j := by
    intro j
    rcases le_or_gt j k with hjk | hjk
    · have e : ⌊(2:ℝ)^j * x⌋₊ = ⌊(2:ℝ)^j * y⌋₊ :=
        le_antisymm (fab_floor_ge y x j k hy.1 hx.1 hjk h.symm) (fab_floor_ge x y j k hx.1 hy.1 hjk h)
      unfold fabT; rw [e, sub_self, norm_zero]; positivity
    · unfold fabT fabE
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < (1/4:ℝ)^j * Real.exp (-(4:ℝ)^j))]
      have hfx : (⌊(2:ℝ)^j * x⌋₊ : ℝ) ≤ 2^j := by
        refine (Nat.floor_le (by have := hx.1; positivity)).trans ?_
        have := hx.2; have : (0:ℝ) < 2^j := by positivity
        nlinarith
      have hfy : (⌊(2:ℝ)^j * y⌋₊ : ℝ) ≤ 2^j := by
        refine (Nat.floor_le (by have := hy.1; positivity)).trans ?_
        have := hy.2; have : (0:ℝ) < 2^j := by positivity
        nlinarith
      have habs : |(⌊(2:ℝ)^j * x⌋₊ : ℝ) - (⌊(2:ℝ)^j * y⌋₊ : ℝ)| ≤ 2^j := by
        rw [abs_le]; constructor
        · linarith [Nat.cast_nonneg (α := ℝ) ⌊(2:ℝ)^j * x⌋₊]
        · linarith [Nat.cast_nonneg (α := ℝ) ⌊(2:ℝ)^j * y⌋₊]
      have hexp : Real.exp (-(4:ℝ)^j) ≤ c := by
        rw [hc]; apply Real.exp_le_exp.mpr
        have : (4:ℝ)^(k+1) ≤ 4^j := pow_le_pow_right₀ (by norm_num) hjk
        linarith
      have h3 : (1/4:ℝ)^j * (2:ℝ)^j = (1/2:ℝ)^j := by rw [← mul_pow]; norm_num
      calc (1/4:ℝ)^j * Real.exp (-(4:ℝ)^j) * |(⌊(2:ℝ)^j * x⌋₊ : ℝ) - (⌊(2:ℝ)^j * y⌋₊ : ℝ)|
          ≤ (1/4:ℝ)^j * c * 2^j := by gcongr
        _ = c * (1/2:ℝ)^j := by rw [← h3]; ring
  have hsub : fabPhi x - fabPhi y = ∑' j, (fabT x j - fabT y j) := by
    unfold fabPhi; exact ((fab_summable x).tsum_sub (fab_summable y)).symm
  rw [hsub, ← Real.norm_eq_abs, mul_comm]
  exact tsum_of_norm_bounded hsum hb

noncomputable def fabF (x : ℝ) : ℂ := (fabPhi x : ℂ)

lemma fabF_meas : Measurable fabF := Complex.measurable_ofReal.comp fabPhi_mono.measurable

noncomputable def fabMu : Measure ℂ := Measure.map fabF (volume.restrict (Ico (0:ℝ) 1))

lemma fab_pot (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    ∫⁻ w, ENNReal.ofReal (-Real.log ‖fabF x - w‖) ∂fabMu = ⊤ := by
  have hmeas : Measurable (fun w : ℂ => ENNReal.ofReal (-Real.log ‖fabF x - w‖)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg)
  unfold fabMu
  rw [lintegral_map hmeas fabF_meas]
  have hnorm : ∀ y, ‖fabF x - fabF y‖ = |fabPhi x - fabPhi y| := by
    intro y; unfold fabF; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [hnorm]
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (r:ℝ) ≤ 2^k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r:ℝ) (one_lt_two)
    exact ⟨k, hk.le⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(2:ℝ)^k * x⌋₊ := ⟨_, rfl⟩
  have h2k : (0:ℝ) < 2^k := by positivity
  have hx0 : (0:ℝ) ≤ 2^k * x := mul_nonneg h2k.le hx.1
  have hJsub : Ico ((m:ℝ)/2^k) (((m:ℝ)+1)/2^k) ⊆ Ico (0:ℝ) 1 := by
    intro y hy
    have hm2 : (m:ℝ) + 1 ≤ 2^k := by
      have : m < 2^k := by
        rw [hm, Nat.floor_lt hx0]; push_cast; nlinarith [hx.2]
      exact_mod_cast this
    constructor
    · exact le_trans (by positivity) hy.1
    · exact lt_of_lt_of_le hy.2 ((div_le_one h2k).mpr hm2)
  have hJfl : ∀ y ∈ Ico ((m:ℝ)/2^k) (((m:ℝ)+1)/2^k), ⌊(2:ℝ)^k * y⌋₊ = m := by
    intro y hy
    have h1 : (m:ℝ) ≤ 2^k * y := by have := hy.1; rw [div_le_iff₀ h2k] at this; linarith
    have h2 : 2^k * y < (m:ℝ) + 1 := by have := hy.2; rw [lt_div_iff₀ h2k] at this; linarith
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) h1)]; exact ⟨h1, h2⟩
  have hpt : ∀ y ∈ Ico ((m:ℝ)/2^k) (((m:ℝ)+1)/2^k) \ {x},
      ENNReal.ofReal ((4:ℝ)^k) ≤ ENNReal.ofReal (-Real.log |fabPhi x - fabPhi y|) := by
    rintro y ⟨hy, hyx⟩
    apply ENNReal.ofReal_le_ofReal
    have hne : fabPhi x ≠ fabPhi y := by
      rcases lt_or_gt_of_ne (show y ≠ x from hyx) with h | h
      · exact (fabPhi_strict y x (hJsub hy).1 h).ne'
      · exact (fabPhi_strict x y hx.1 h).ne
    have hpos : 0 < |fabPhi x - fabPhi y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := fab_flat x y k hx (hJsub hy) (by rw [hJfl y hy, hm])
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    have h4 : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
    have h5 : (4:ℝ)^(k+1) = 4 * 4^k := by ring
    linarith
  have hvol : volume (Ico ((m:ℝ)/2^k) (((m:ℝ)+1)/2^k) \ {x}) = ENNReal.ofReal (1/2^k) := by
    rw [measure_sdiff_null (by simp), Real.volume_Ico]; congr 1; field_simp; ring
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal ((4:ℝ)^k) * ENNReal.ofReal (1/2^k) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have h6 : (4:ℝ)^k * (1/2^k) = 2^k := by
          rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]; field_simp
        rw [h6]; exact hk
    _ = ∫⁻ _ in Ico ((m:ℝ)/2^k) (((m:ℝ)+1)/2^k) \ {x}, ENNReal.ofReal ((4:ℝ)^k) := by
        rw [setLIntegral_const, hvol]
    _ ≤ ∫⁻ y in Ico ((m:ℝ)/2^k) (((m:ℝ)+1)/2^k) \ {x},
          ENNReal.ofReal (-Real.log |fabPhi x - fabPhi y|) :=
        setLIntegral_mono' (measurableSet_Ico.diff (measurableSet_singleton x)) hpt
    _ ≤ ∫⁻ y in Ico (0:ℝ) 1, ENNReal.ofReal (-Real.log |fabPhi x - fabPhi y|) :=
        lintegral_mono_set (sdiff_subset.trans hJsub)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_363061.main := by
  have hK : MeasurableSet (Metric.closedBall (0:ℂ) (OMA.fabPhi 1))ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  refine ⟨OMA.fabMu, ?_, ⟨Metric.closedBall 0 (OMA.fabPhi 1), isCompact_closedBall _ _, ?_⟩,
    ?_, ?_⟩
  · unfold OMA.fabMu; infer_instance
  · have hempty : OMA.fabF ⁻¹' (Metric.closedBall (0:ℂ) (OMA.fabPhi 1))ᶜ ∩ Ico (0:ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, mem_empty_iff_false, iff_false, not_and]
      intro hn hy
      apply hn
      unfold OMA.fabF
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (OMA.fabPhi_nonneg y)]
      exact OMA.fabPhi_mono hy.2.le
    unfold OMA.fabMu
    rw [Measure.map_apply OMA.fabF_meas hK, Measure.restrict_apply (OMA.fabF_meas hK), hempty,
      measure_empty]
  · intro z
    unfold OMA.fabMu
    rw [Measure.map_apply OMA.fabF_meas (measurableSet_singleton z),
      Measure.restrict_apply (OMA.fabF_meas (measurableSet_singleton z))]
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    have hab : OMA.fabPhi a = OMA.fabPhi b :=
      Complex.ofReal_injective (ha.1.trans hb.1.symm)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (OMA.fabPhi_strict a b ha.2.1 h).ne hab
    · exact (OMA.fabPhi_strict b a hb.2.1 h).ne' hab
  · have hsub : Ico (0:ℝ) 1 ⊆ OMA.fabF ⁻¹'
        {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂OMA.fabMu = ⊤} :=
      fun x hx => OMA.fab_pot x hx
    calc (0:ℝ≥0∞) < volume (Ico (0:ℝ) 1) := by simp
      _ = (volume.restrict (Ico (0:ℝ) 1)) (Ico (0:ℝ) 1) := by
          rw [Measure.restrict_apply measurableSet_Ico, inter_self]
      _ ≤ (volume.restrict (Ico (0:ℝ) 1)) (OMA.fabF ⁻¹'
            {z : ℂ | ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂OMA.fabMu = ⊤}) :=
          measure_mono hsub
      _ ≤ _ := Measure.le_map_apply OMA.fabF_meas.aemeasurable _
