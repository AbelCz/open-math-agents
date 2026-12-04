import OMAStatements.S_arxiv_1802_05904

open MeasureTheory Set Metric OMA.S_arxiv_1802_05904

namespace Fab4AF

theorem cs (g : ℝ → ℝ) (hg : Continuous g) (a t : ℝ) (hat : a ≤ t) :
    (∫ x in a..t, g x) ^ 2 ≤ (t - a) * ∫ x in a..t, g x ^ 2 := by
  rcases hat.eq_or_lt with rfl | hlt
  · simp
  set J := ∫ x in a..t, g x with hJ
  have e : ∀ x, ((t - a) * g x - J) ^ 2 = (t - a) ^ 2 * g x ^ 2 - 2 * (t - a) * J * g x + J ^ 2 := by
    intro x; ring
  have i1 : IntervalIntegrable (fun x => (t - a) ^ 2 * g x ^ 2) volume a t :=
    (by fun_prop : Continuous fun x => (t - a) ^ 2 * g x ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2 * (t - a) * J * g x) volume a t :=
    (by fun_prop : Continuous fun x => 2 * (t - a) * J * g x).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => J ^ 2) volume a t := intervalIntegrable_const
  have h0 : 0 ≤ ∫ x in a..t, ((t - a) * g x - J) ^ 2 :=
    intervalIntegral.integral_nonneg hat (fun x _ => sq_nonneg _)
  simp_rw [e] at h0
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ← hJ] at h0
  have hpos : 0 < t - a := sub_pos.mpr hlt
  have h1 : 0 ≤ (t - a) * ((t - a) * (∫ x in a..t, g x ^ 2) - J ^ 2) := by nlinarith
  have h2 := nonneg_of_mul_nonneg_right h1 hpos
  linarith

theorem poinc (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G) (a b : ℝ) (hab : a ≤ b) (h0 : G a = 0) :
    ∫ t in a..b, G t ^ 2 ≤ (b - a) ^ 2 * ∫ t in a..b, deriv G t ^ 2 := by
  have hd : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd2 : Continuous fun t => deriv G t ^ 2 := by fun_prop
  have hI : 0 ≤ ∫ t in a..b, deriv G t ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have key : ∀ t ∈ Icc a b, G t ^ 2 ≤ (b - a) * ∫ t in a..b, deriv G t ^ 2 := by
    intro t ht
    have e1 : G t = ∫ x in a..t, deriv G x := by
      have := intervalIntegral.integral_deriv_eq_sub (a := a) (b := t) (f := G)
        (fun x _ => hdiff x) (hd.intervalIntegrable (μ := volume) a t)
      rw [this, h0, sub_zero]
    have e2 := cs (deriv G) hd a t ht.1
    have e3 : ∫ x in a..t, deriv G x ^ 2 ≤ ∫ x in a..b, deriv G x ^ 2 := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hd2.intervalIntegrable (μ := volume) a t) (hd2.intervalIntegrable (μ := volume) t b)
      have h4 : 0 ≤ ∫ x in t..b, deriv G x ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 (fun x _ => sq_nonneg _)
      linarith
    have e4 : 0 ≤ ∫ x in a..t, deriv G x ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun x _ => sq_nonneg _)
    rw [e1]
    refine e2.trans ?_
    have : t - a ≤ b - a := by linarith [ht.2]
    have h5 : 0 ≤ t - a := by linarith [ht.1]
    nlinarith
  have hG2 : Continuous fun t => G t ^ 2 := by
    have := hG.continuous
    fun_prop
  have := intervalIntegral.integral_mono_on hab (hG2.intervalIntegrable (μ := volume) a b)
    (intervalIntegrable_const (μ := volume) (c := (b - a) * ∫ t in a..b, deriv G t ^ 2)) key
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  rw [sq, mul_assoc]
  exact this


noncomputable def zc (ε : ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 + ε, 0]

noncomputable def q (ε t : ℝ) : ℝ := (1 - ε) ^ 2 + 4 * (1 + ε) * (1 - Real.cos t)

noncomputable def Φ (r : ℝ) : ℝ := (1 - r) ^ 8 * (32 * r ^ 3 + 25 * r ^ 2 + 8 * r + 1)

noncomputable def F (ε t : ℝ) : ℝ := Φ (Real.sqrt (q ε t))

noncomputable def κ (ε : ℝ) : ℝ := 1 - (1 - (1 - ε) ^ 2) / (4 * (1 + ε))

theorem dist_eq (ε t : ℝ) : dist (circle t) (zc ε) = Real.sqrt (q ε t) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, circle, zc, q]
  simp [Real.dist_eq, sq_abs]
  linear_combination 4 * Real.sin_sq_add_cos_sq t + 4 * sq_abs (Real.sin t)

theorem q_sub (ε t : ℝ) (hε : 0 < ε) : q ε t - 1 = 4 * (1 + ε) * (κ ε - Real.cos t) := by
  unfold q κ
  have : (1 + ε) ≠ 0 := by positivity
  field_simp
  ring

theorem q_pos (ε t : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) : 0 < q ε t := by
  unfold q
  have h1 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have h2 : 0 < (1 - ε) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  have h3 : 0 ≤ 4 * (1 + ε) * (1 - Real.cos t) := by positivity
  linarith

theorem f_eq_F (ε t : ℝ) (hε : 0 < ε) (h : κ ε ≤ Real.cos t) :
    traceCenter (zc ε) t = F ε t := by
  unfold traceCenter kernel F Φ
  rw [dist_eq]
  have hq : q ε t ≤ 1 := by
    have := q_sub ε t hε
    have h2 : 4 * (1 + ε) * (κ ε - Real.cos t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  have hs : Real.sqrt (q ε t) ≤ 1 := Real.sqrt_le_one.mpr hq
  rw [max_eq_left (by linarith)]

theorem f_eq_zero (ε t : ℝ) (hε : 0 < ε) (h : Real.cos t ≤ κ ε) :
    traceCenter (zc ε) t = 0 := by
  unfold traceCenter kernel
  rw [dist_eq]
  have hq : 1 ≤ q ε t := by
    have := q_sub ε t hε
    have h2 : 0 ≤ 4 * (1 + ε) * (κ ε - Real.cos t) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hs : 1 ≤ Real.sqrt (q ε t) := by
    rw [Real.one_le_sqrt]
    exact hq
  rw [max_eq_right (by linarith)]
  simp

theorem contDiff_F (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) : ContDiff ℝ 1 (F ε) := by
  have hq : ContDiff ℝ 1 (fun t => q ε t) := by
    unfold q
    fun_prop
  have hs : ContDiff ℝ 1 (fun t => Real.sqrt (q ε t)) :=
    hq.sqrt (fun t => (q_pos ε t hε hε1).ne')
  have hΦ : ContDiff ℝ 1 Φ := by
    unfold Φ
    fun_prop
  exact hΦ.comp hs

theorem κ_bounds (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    0 < κ ε ∧ κ ε < 1 ∧ 1 - κ ε ≤ ε / 2 := by
  unfold κ
  have h1 : (0 : ℝ) < 4 * (1 + ε) := by positivity
  have e : (1 - (1 - ε) ^ 2) / (4 * (1 + ε)) = ε * (2 - ε) / (4 * (1 + ε)) := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_one h1]
    nlinarith
  · have : 0 < ε * (2 - ε) / (4 * (1 + ε)) := by
      apply div_pos _ h1
      nlinarith
    linarith
  · rw [sub_sub_cancel, div_le_iff₀ h1]
    nlinarith

noncomputable def τ (ε : ℝ) : ℝ := Real.arccos (κ ε)

theorem τ_facts (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    0 < τ ε ∧ τ ε ≤ Real.pi ∧ Real.cos (τ ε) = κ ε ∧ τ ε ^ 2 ≤ 3 * ε := by
  obtain ⟨k0, k1, k2⟩ := κ_bounds ε hε hε1
  have hpos : 0 < τ ε := Real.arccos_pos.mpr k1
  have hpi : τ ε ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos (τ ε) = κ ε := Real.cos_arccos (by linarith) k1.le
  refine ⟨hpos, hpi, hcos, ?_⟩
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := τ ε) (by rw [abs_of_pos hpos]; exact hpi)
  rw [hcos] at h1
  have hpi2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hpp : 0 < Real.pi ^ 2 := by positivity
  have h2 : 2 / Real.pi ^ 2 * τ ε ^ 2 ≤ ε / 2 := by linarith
  have h3 : τ ε ^ 2 = Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * τ ε ^ 2) := by field_simp
  rw [h3]
  have h4 : 0 ≤ 2 / Real.pi ^ 2 * τ ε ^ 2 := by positivity
  nlinarith

theorem in_supp (ε t : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (h : |t| ≤ τ ε) : κ ε ≤ Real.cos t := by
  obtain ⟨_, hpi, hcos, _⟩ := τ_facts ε hε hε1
  rw [← hcos, ← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hpi h

theorem in_supp_strict (ε t : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (h : |t| < τ ε) :
    κ ε < Real.cos t := by
  obtain ⟨_, hpi, hcos, _⟩ := τ_facts ε hε hε1
  rw [← hcos, ← Real.cos_abs t]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hpi h

theorem out_supp (ε t : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (h1 : τ ε ≤ |t|) (h2 : |t| ≤ Real.pi) :
    Real.cos t ≤ κ ε := by
  obtain ⟨hpos, hpi, hcos, _⟩ := τ_facts ε hε hε1
  rw [← hcos, ← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hpos.le h2 h1

theorem F_left (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) : F ε (-τ ε) = 0 := by
  obtain ⟨hpos, hpi, hcos, _⟩ := τ_facts ε hε hε1
  have h := q_sub ε (-τ ε) hε
  rw [Real.cos_neg, hcos, sub_self, mul_zero] at h
  have hq : q ε (-τ ε) = 1 := by linarith
  unfold F Φ
  rw [hq, Real.sqrt_one]
  norm_num

theorem F_pos (ε t : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (h : |t| < τ ε) : 0 < F ε t := by
  have hc := in_supp_strict ε t hε hε1 h
  have h1 := q_sub ε t hε
  have h2 : 4 * (1 + ε) * (κ ε - Real.cos t) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hq : q ε t < 1 := by linarith
  have hs : Real.sqrt (q ε t) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hq
  have hs0 : 0 ≤ Real.sqrt (q ε t) := Real.sqrt_nonneg _
  unfold F Φ
  have : 0 < 1 - Real.sqrt (q ε t) := by linarith
  positivity

theorem l2_f (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    l2Sq (traceCenter (zc ε)) = ∫ t in (-τ ε)..(τ ε), F ε t ^ 2 := by
  obtain ⟨hpos, hpi, hcos, _⟩ := τ_facts ε hε hε1
  unfold l2Sq
  have h1 : ∀ t ∈ Icc (-Real.pi) Real.pi, traceCenter (zc ε) t ^ 2 =
      (Icc (-τ ε) (τ ε)).indicator (fun t => F ε t ^ 2) t := by
    intro t ht
    by_cases hin : t ∈ Icc (-τ ε) (τ ε)
    · rw [indicator_of_mem hin, f_eq_F ε t hε (in_supp ε t hε hε1 (abs_le.mpr hin))]
    · rw [indicator_of_notMem hin, f_eq_zero ε t hε (out_supp ε t hε hε1 ?_ (abs_le.mpr ht))]
      · norm_num
      · by_contra hlt
        exact hin (abs_le.mp (not_le.mp hlt).le)
  rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc (by linarith) hpi),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

theorem l2_df (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    l2Sq (deriv (traceCenter (zc ε))) = ∫ t in (-τ ε)..(τ ε), deriv (F ε) t ^ 2 := by
  obtain ⟨hpos, hpi, hcos, _⟩ := τ_facts ε hε hε1
  unfold l2Sq
  have hc : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({-Real.pi, -τ ε, τ ε, Real.pi} : Set ℝ) :=
    Set.Countable.ae_notMem (Set.toFinite _).countable volume
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (-Real.pi) Real.pi →
      deriv (traceCenter (zc ε)) t ^ 2 =
      (Ioo (-τ ε) (τ ε)).indicator (fun t => deriv (F ε) t ^ 2) t := by
    filter_upwards [hc] with t htn ht
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at htn
    obtain ⟨n1, n2, n3, n4⟩ := htn
    by_cases hin : t ∈ Ioo (-τ ε) (τ ε)
    · rw [indicator_of_mem hin]
      have : traceCenter (zc ε) =ᶠ[nhds t] F ε := by
        filter_upwards [isOpen_Ioo.mem_nhds hin] with s hs
        exact f_eq_F ε s hε (in_supp ε s hε hε1 (abs_le.mpr ⟨hs.1.le, hs.2.le⟩))
      rw [this.deriv_eq]
    · rw [indicator_of_notMem hin]
      have hU : IsOpen {s : ℝ | τ ε < |s| ∧ |s| < Real.pi} :=
        (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
      have htU : t ∈ {s : ℝ | τ ε < |s| ∧ |s| < Real.pi} := by
        constructor
        · by_contra hle
          have hle' := abs_le.mp (not_lt.mp hle)
          apply hin
          exact ⟨lt_of_le_of_ne hle'.1 (Ne.symm n2), lt_of_le_of_ne hle'.2 n3⟩
        · rw [abs_lt]
          exact ⟨lt_of_le_of_ne ht.1 (Ne.symm n1), lt_of_le_of_ne ht.2 n4⟩
      have : traceCenter (zc ε) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [hU.mem_nhds htU] with s hs
        exact f_eq_zero ε s hε (out_supp ε s hε hε1 hs.1.le hs.2.le)
      rw [this.deriv_eq]
      simp
  rw [setIntegral_congr_ae measurableSet_Icc h1, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) hpi)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]

theorem int_pos (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    0 < ∫ t in (-τ ε)..(τ ε), F ε t ^ 2 := by
  obtain ⟨hpos, hpi, hcos, _⟩ := τ_facts ε hε hε1
  have hc : Continuous fun t => F ε t ^ 2 := by
    have := (contDiff_F ε hε hε1).continuous
    fun_prop
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
  · intro t ht
    have := F_pos ε t hε hε1 (abs_lt.mpr ht)
    positivity
  · linarith

theorem dist_zc (a b : ℝ) : dist (zc a) (zc b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [zc, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem zc_mem (a : ℝ) (h : |1 + a| < 2) : zc a ∈ disk := by
  unfold disk
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
  simp [zc, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  exact h

theorem card_bound (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ S : Finset Plane, (↑S : Set Plane) ⊆ disk →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ dist u v) → S.card ≤ N := by
  have htb : TotallyBounded disk :=
    (isCompact_closedBall (0 : Plane) 2).totallyBounded.subset ball_subset_closedBall
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp htb (δ / 2) (by positivity)
  refine ⟨ht.toFinset.card, ?_⟩
  intro S hS hsep
  have hex : ∀ x ∈ S, ∃ y, y ∈ ht.toFinset ∧ dist x y < δ / 2 := by
    intro x hx
    have := hcov (hS (Finset.mem_coe.mpr hx))
    simp only [mem_iUnion, mem_ball, exists_prop] at this
    obtain ⟨y, hy, hd⟩ := this
    exact ⟨y, ht.mem_toFinset.mpr hy, hd⟩
  choose! f hf using hex
  apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
  intro a ha b hb hab
  by_contra hne
  have h1 := hsep a ha b hb hne
  have h2 := (hf a ha).2
  have h3 := (hf b hb).2
  have h4 := dist_triangle a (f a) b
  rw [hab, dist_comm (f b) b] at h4
  rw [hab] at h2
  linarith

theorem maxsep (z : Plane) (hz : z ∈ disk) (δ : ℝ) (hδ : 0 < δ) :
    ∃ X : Finset Plane, z ∈ X ∧ (↑X : Set Plane) ⊆ disk ∧
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v → δ ≤ dist u v) ∧ ∀ y ∈ disk, ∃ x ∈ X, dist y x < δ := by
  classical
  obtain ⟨N, hN⟩ := card_bound δ hδ
  have key : ∀ k : ℕ, ∀ S : Finset Plane, z ∈ S → (↑S : Set Plane) ⊆ disk →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ dist u v) → N - S.card ≤ k →
      ∃ X : Finset Plane, z ∈ X ∧ (↑X : Set Plane) ⊆ disk ∧
        (∀ u ∈ X, ∀ v ∈ X, u ≠ v → δ ≤ dist u v) ∧ ∀ y ∈ disk, ∃ x ∈ X, dist y x < δ := by
    intro k
    induction k with
    | zero =>
      intro S hzS hS hsep hk
      by_cases hmax : ∀ y ∈ disk, ∃ x ∈ S, dist y x < δ
      · exact ⟨S, hzS, hS, hsep, hmax⟩
      · exfalso
        push_neg at hmax
        obtain ⟨y, hy, hyS⟩ := hmax
        have hynot : y ∉ S := by
          intro hyin
          have := hyS y hyin
          rw [dist_self] at this
          linarith
        have hsub : (↑(insert y S) : Set Plane) ⊆ disk := by
          intro x hx
          rw [Finset.coe_insert] at hx
          rcases hx with rfl | hx
          · exact hy
          · exact hS hx
        have hsep' : ∀ u ∈ insert y S, ∀ v ∈ insert y S, u ≠ v → δ ≤ dist u v := by
          intro u hu v hv huv
          rw [Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact absurd rfl huv
          · exact hyS v hv
          · rw [dist_comm]; exact hyS u hu
          · exact hsep u hu v hv huv
        have := hN (insert y S) hsub hsep'
        rw [Finset.card_insert_of_notMem hynot] at this
        omega
    | succ k ih =>
      intro S hzS hS hsep hk
      by_cases hmax : ∀ y ∈ disk, ∃ x ∈ S, dist y x < δ
      · exact ⟨S, hzS, hS, hsep, hmax⟩
      · push_neg at hmax
        obtain ⟨y, hy, hyS⟩ := hmax
        have hynot : y ∉ S := by
          intro hyin
          have := hyS y hyin
          rw [dist_self] at this
          linarith
        have hsub : (↑(insert y S) : Set Plane) ⊆ disk := by
          intro x hx
          rw [Finset.coe_insert] at hx
          rcases hx with rfl | hx
          · exact hy
          · exact hS hx
        have hsep' : ∀ u ∈ insert y S, ∀ v ∈ insert y S, u ≠ v → δ ≤ dist u v := by
          intro u hu v hv huv
          rw [Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact absurd rfl huv
          · exact hyS v hv
          · rw [dist_comm]; exact hyS u hu
          · exact hsep u hu v hv huv
        apply ih (insert y S) (Finset.mem_insert_of_mem hzS) hsub hsep'
        rw [Finset.card_insert_of_notMem hynot]
        omega
  apply key N {z} (Finset.mem_singleton_self z)
  · intro x hx
    rw [Finset.coe_singleton, mem_singleton_iff] at hx
    rw [hx]; exact hz
  · intro u hu v hv huv
    rw [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · omega

theorem fill_bounds (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (X : Finset Plane) (hzX : zc ε ∈ X)
    (hsep : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → δ ≤ dist u v)
    (hmax : ∀ y ∈ disk, ∃ x ∈ X, dist y x < δ) :
    δ / 2 ≤ fill X ∧ fill X ≤ δ := by
  have hy : zc (ε - δ / 2) ∈ disk := by
    apply zc_mem
    rw [abs_lt]
    constructor <;> linarith
  have hub : ∀ b ∈ (fun y : Plane => infDist y (↑X : Set Plane)) '' disk, b ≤ δ := by
    rintro _ ⟨y, hyd, rfl⟩
    obtain ⟨x, hx, hlt⟩ := hmax y hyd
    exact (Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hx)).trans hlt.le
  constructor
  · unfold fill
    refine le_trans ?_ (le_csSup ⟨δ, hub⟩ (mem_image_of_mem _ hy))
    rw [Metric.le_infDist ⟨zc ε, Finset.mem_coe.mpr hzX⟩]
    intro x hx
    have hd : dist (zc (ε - δ / 2)) (zc ε) = δ / 2 := by
      rw [dist_zc, show ε - δ / 2 - ε = -(δ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    by_cases hxz : x = zc ε
    · rw [hxz, hd]
    · have h1 := hsep x hx (zc ε) hzX hxz
      have h2 := dist_triangle x (zc (ε - δ / 2)) (zc ε)
      rw [dist_comm x (zc (ε - δ / 2))] at h2
      linarith
  · unfold fill
    exact csSup_le ⟨_, mem_image_of_mem _ hy⟩ hub

end Fab4AF

open Fab4AF in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1802_05904.main) := by
  rintro ⟨A, h₀, hA, hh, H⟩
  classical
  set δ : ℝ := min h₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hh one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set B : ℝ := A * (2 / δ) ^ 3 with hBdef
  have hB : 0 < B := by positivity
  set ε : ℝ := min (1 / 4) (1 / (24 * (B + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / (24 * (B + 1)) := min_le_right _ _
  obtain ⟨hτpos, hτpi, hcos, hτ2⟩ := τ_facts ε hε hε1
  have hz : zc ε ∈ disk := by
    apply zc_mem
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨X, hzX, hXd, hsep, hmax⟩ := maxsep (zc ε) hz δ hδ
  obtain ⟨hf1, hf2⟩ := fill_bounds ε δ hε hε1 hδ hδ1 X hzX hsep hmax
  have hfpos : 0 < fill X := by linarith
  have hbt : boundaryTrace X (fun x => if x = zc ε then (1 : ℝ) else 0) = traceCenter (zc ε) := by
    funext t
    unfold boundaryTrace
    rw [Finset.sum_eq_single_of_mem (zc ε) hzX (by intro b _ hb; simp [hb])]
    simp
  have Hx := H X hXd hfpos (hf2.trans (min_le_left _ _))
    (fun u hu v hv huv => hf2.trans (hsep u hu v hv huv)) (fun x => if x = zc ε then (1 : ℝ) else 0)
  rw [hbt] at Hx
  unfold h32Sq at Hx
  rw [l2_f ε hε hε1, l2_df ε hε hε1] at Hx
  have hD : 0 ≤ ∫ t in Icc (-Real.pi) Real.pi, ∫ u in Icc (-Real.pi) Real.pi,
      (deriv (traceCenter (zc ε)) t - deriv (traceCenter (zc ε)) u) ^ 2 /
        (min |t - u| (2 * Real.pi - |t - u|)) ^ 2 :=
    integral_nonneg (fun t => integral_nonneg (fun u => by positivity))
  have hI0 := int_pos ε hε hε1
  have hP := poinc (F ε) (contDiff_F ε hε hε1) (-τ ε) (τ ε) (by linarith) (F_left ε hε hε1)
  have hI1 : 0 ≤ ∫ t in (-τ ε)..(τ ε), deriv (F ε) t ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
  have hinv : (fill X)⁻¹ ^ 3 ≤ (2 / δ) ^ 3 := by
    apply pow_le_pow_left₀ (inv_nonneg.mpr hfpos.le)
    have := inv_anti₀ (by positivity : 0 < δ / 2) hf1
    rwa [inv_div] at this
  have hAB : A * (fill X)⁻¹ ^ 3 ≤ B := mul_le_mul_of_nonneg_left hinv hA.le
  have hk : (τ ε - -τ ε) ^ 2 * (2 * (B + 1)) ≤ 1 := by
    have h1 : ε * (24 * (B + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hε2
      exact hε2
    have h2 : (τ ε - -τ ε) ^ 2 = 4 * τ ε ^ 2 := by ring
    rw [h2]
    nlinarith
  set I0 := ∫ t in (-τ ε)..(τ ε), F ε t ^ 2 with hI0def
  set I1 := ∫ t in (-τ ε)..(τ ε), deriv (F ε) t ^ 2 with hI1def
  have h5 : I0 * (2 * (B + 1)) ≤ I1 := by
    calc I0 * (2 * (B + 1)) ≤ (τ ε - -τ ε) ^ 2 * I1 * (2 * (B + 1)) :=
          mul_le_mul_of_nonneg_right hP (by positivity)
      _ = (τ ε - -τ ε) ^ 2 * (2 * (B + 1)) * I1 := by ring
      _ ≤ 1 * I1 := mul_le_mul_of_nonneg_right hk hI1
      _ = I1 := one_mul _
  have h6 : A * (fill X)⁻¹ ^ 3 * I0 ≤ B * I0 := mul_le_mul_of_nonneg_right hAB hI0.le
  nlinarith
