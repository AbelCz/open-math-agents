import OMAStatements.S_mo_456991
import Mathlib

open MeasureTheory OMA.S_mo_456991

namespace Son18

lemma meas_eq {X : Type} [MeasurableSpace X] (s : SignedMeasure X) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : s = P.toSignedMeasure - Q.toSignedMeasure) :
    s.toJordanDecomposition.posPart + Q = P + s.toJordanDecomposition.negPart := by
  have hs := SignedMeasure.toSignedMeasure_toJordanDecomposition s
  ext A hA
  have h1 := congrArg (fun v : SignedMeasure X => v A) (hs.trans h)
  simp only [JordanDecomposition.toSignedMeasure] at h1
  rw [Measure.toSignedMeasure_sub_apply hA, Measure.toSignedMeasure_sub_apply hA] at h1
  rw [Measure.add_apply, Measure.add_apply]
  have e1 := measure_ne_top s.toJordanDecomposition.posPart A
  have e2 := measure_ne_top s.toJordanDecomposition.negPart A
  have e3 := measure_ne_top P A
  have e4 := measure_ne_top Q A
  simp only [Measure.real] at h1
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨e1, e4⟩) (ENNReal.add_ne_top.2 ⟨e3, e2⟩),
    ENNReal.toReal_add e1 e4, ENNReal.toReal_add e3 e2]
  linarith

lemma sInt_eq {X : Type} [MeasurableSpace X] (s : SignedMeasure X) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : s = P.toSignedMeasure - Q.toSignedMeasure) (f : X → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) :
    sInt s f = ∫ x, f x ∂P - ∫ x, f x ∂Q := by
  have hm := meas_eq s P Q h
  have hint : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs] using hC x))
  have := congrArg (fun m : Measure X => ∫ x, f x ∂m) hm
  beta_reduce at this
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _)] at this
  unfold sInt
  linarith


open scoped NNReal ENNReal

section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def pm (a : X) : Measure X := (2⁻¹ : ℝ≥0) • Measure.dirac a

instance (a : X) : IsFiniteMeasure (pm a) := by unfold pm; infer_instance

noncomputable def jd (x0 a : X) (h : a ≠ x0) : JordanDecomposition X :=
  ⟨pm a, pm x0, by
    refine ⟨{x0}, measurableSet_singleton x0, ?_, ?_⟩
    · simp [pm, Measure.dirac_apply' _ (measurableSet_singleton x0), h]
    · simp [pm, Measure.dirac_apply' _ (measurableSet_singleton x0).compl]⟩

noncomputable def uu (x0 a : X) : SignedMeasure X :=
  (pm a).toSignedMeasure - (pm x0).toSignedMeasure

lemma uu_jd (x0 a : X) (h : a ≠ x0) : (uu x0 a).toJordanDecomposition = jd x0 a h :=
  SignedMeasure.toJordanDecomposition_eq rfl

lemma uu_tv (x0 a : X) (h : a ≠ x0) : (uu x0 a).totalVariation = pm a + pm x0 := by
  unfold SignedMeasure.totalVariation
  rw [uu_jd x0 a h]
  rfl

lemma pm_univ (a : X) : pm a Set.univ = 2⁻¹ := by
  simp [pm]

lemma uu_mem (x0 a : X) (h : a ≠ x0) (h1 : dist a x0 ≤ 1) : uu x0 a ∈ M x0 := by
  have hs : ∀ y : X, MeasurableSet ({y} : Set X) := fun y => measurableSet_singleton y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uu_tv x0 a h]
    refine ⟨?_⟩
    intro U hU r hr
    refine ⟨U ∩ {a, x0}, Set.inter_subset_left, ?_, ?_⟩
    · exact ((Set.toFinite ({a, x0} : Set X)).subset Set.inter_subset_right).isCompact
    · have hc : (pm a + pm x0) ({a, x0}ᶜ) = 0 := by
        have : MeasurableSet ({a, x0} : Set X) := by
          rw [Set.insert_eq]; exact (hs a).union (hs x0)
        simp [pm, Measure.dirac_apply' _ this.compl]
      rwa [measure_inter_conull hc]
  · unfold uu
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    simp [pm, Measure.real]
  · rw [uu_tv x0 a h]
    simp [pm, ENNReal.inv_two_add_inv_two]
  · rw [uu_tv x0 a h, lintegral_add_measure]
    have e : ENNReal.ofReal (dist a x0) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
    simp [pm, lintegral_dirac]
    rw [ENNReal.smul_def, smul_eq_mul]
    calc (↑(2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist a x0) ≤ ↑(2⁻¹ : ℝ≥0) * 1 := by gcongr
      _ ≤ 1 := by
        rw [mul_one, ENNReal.coe_inv two_ne_zero]
        exact ENNReal.inv_le_one.2 (by norm_num)

noncomputable def ff (a : X) (x : X) : ℝ := max (1/2 - dist x a) 0

lemma ff_lip (a : X) : LipschitzWith 1 (ff a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, ff]
  have h1 : |dist x a - dist y a| ≤ dist x y := abs_dist_sub_le x y a
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have : (1/2 - dist x a) - (1/2 - dist y a) = -(dist x a - dist y a) := by ring
  rw [this, abs_neg]
  exact h1

lemma ff_nonneg (a x : X) : 0 ≤ ff a x := le_max_right _ _

lemma ff_le (a x : X) : ff a x ≤ 1/2 := by
  unfold ff
  refine max_le ?_ (by norm_num)
  linarith [dist_nonneg (x := x) (y := a)]

lemma ff_meas (a : X) : Measurable (ff a) := (ff_lip a).continuous.measurable

lemma ff_zero (a x : X) (h : 1/2 ≤ dist x a) : ff a x = 0 := by
  unfold ff
  exact max_eq_right (by linarith)

lemma ff_self (a : X) : ff a a = 1/2 := by
  simp [ff]

lemma pm_int (f : X → ℝ) (a : X) : ∫ x, f x ∂pm a = (1/2) * f a := by
  unfold pm
  rw [integral_smul_nnreal_measure, integral_dirac]
  simp [NNReal.smul_def]

lemma ff_int (a : X) (m : Measure X) [IsFiniteMeasure m] : Integrable (ff a) m :=
  Integrable.of_bound (ff_meas a).aestronglyMeasurable (1/2)
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ff_nonneg _ _)]; exact ff_le _ _))

lemma ff_int_le (a : X) (m : Measure X) [IsFiniteMeasure m] :
    ∫ x, ff a x ∂m ≤ (1/2) * m.real (Metric.ball a (1/2)) := by
  have h : ∫ x, ff a x ∂m ≤ ∫ x, (Metric.ball a (1/2)).indicator (fun _ => (1/2 : ℝ)) x ∂m := by
    refine integral_mono (ff_int a m) ((integrable_const _).indicator measurableSet_ball) ?_
    intro x
    by_cases hx : x ∈ Metric.ball a (1/2)
    · rw [Set.indicator_of_mem hx]; exact ff_le _ _
    · rw [Set.indicator_of_notMem hx, ff_zero _ _ (by simpa [Metric.mem_ball] using hx)]
  rw [integral_indicator_const _ measurableSet_ball] at h
  simpa [mul_comm] using h

open Filter Topology in
lemma key (x0 : X) (a : ℕ → X) (h1 : ∀ n, dist (a n) x0 = 1)
    (h2 : ∀ n m, n ≠ m → 1 ≤ dist (a n) (a m)) : ¬ KRCompact X x0 := by
  intro H
  have hne : ∀ n, a n ≠ x0 := fun n h => by
    have := h1 n; rw [h] at this; simp at this
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    H (fun n => uu x0 (a n)) (fun n => uu_mem x0 (a n) (hne n) (h1 n).le)
  set jp := μ.toJordanDecomposition.posPart with hjp
  set jn := μ.toJordanDecomposition.negPart with hjn
  have hμ : μ = jp.toSignedMeasure - jn.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition μ).symm
  have hG : ∀ m, sInt (uu x0 (a m) - μ) (ff (a m)) =
      1/4 + ∫ x, ff (a m) x ∂jn - ∫ x, ff (a m) x ∂jp := by
    intro m
    have hs : uu x0 (a m) - μ =
        (pm (a m) + jn).toSignedMeasure - (pm x0 + jp).toSignedMeasure := by
      rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
      unfold uu
      conv_lhs => rw [hμ]
      abel
    rw [sInt_eq _ _ _ hs (ff (a m)) (ff_meas _) (1/2)
      (fun x => by rw [abs_of_nonneg (ff_nonneg _ _)]; exact ff_le _ _)]
    rw [integral_add_measure (ff_int _ _) (ff_int _ _), integral_add_measure (ff_int _ _) (ff_int _ _),
      pm_int, pm_int, ff_self, ff_zero _ _ (by rw [dist_comm, h1]; norm_num)]
    ring
  have hT : Tendsto (fun m => jp.real (Metric.ball (a m) (1/2))) atTop (𝓝 0) := by
    have hdisj : Pairwise (Function.onFun Disjoint fun m => Metric.ball (a m) (1/2)) := by
      intro m n hmn
      exact Metric.ball_disjoint_ball (by have := h2 m n hmn; linarith)
    have hsum : ∑' m, jp (Metric.ball (a m) (1/2)) ≠ ⊤ := by
      rw [← measure_iUnion hdisj (fun m => measurableSet_ball)]
      exact measure_ne_top _ _
    have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simpa [Measure.real, Function.comp_def] using h4
  have hT' := hT.comp hφ.tendsto_atTop
  have e1 : ∀ᶠ k in atTop, ((1/8 : ℝ) : EReal) ≤ KR x0 (uu x0 (a (φ k)) - μ) := by
    filter_upwards [hT'.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with k hk
    have hle : ((sInt (uu x0 (a (φ k)) - μ) (ff (a (φ k))) : ℝ) : EReal) ≤
        KR x0 (uu x0 (a (φ k)) - μ) := by
      unfold KR
      exact le_iSup (fun f : {f : X → ℝ // LipschitzWith 1 f ∧ f x0 = 0} =>
        ((sInt (uu x0 (a (φ k)) - μ) f.1 : ℝ) : EReal))
        ⟨ff (a (φ k)), ff_lip _, ff_zero _ _ (by rw [dist_comm, h1]; norm_num)⟩
    refine le_trans ?_ hle
    rw [EReal.coe_le_coe_iff, hG]
    have := ff_int_le (a (φ k)) jp
    have h5 : 0 ≤ ∫ x, ff (a (φ k)) x ∂jn := integral_nonneg (fun x => ff_nonneg _ _)
    simp only [Function.comp] at hk
    nlinarith
  have e2 : ∀ᶠ k in atTop, KR x0 (uu x0 (a (φ k)) - μ) < ((1/8 : ℝ) : EReal) :=
    hlim.eventually (Iio_mem_nhds (by exact_mod_cast (show (0:ℝ) < 1/8 by norm_num)))
  obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
  exact absurd hk1 (not_le.2 hk2)

end


/-- A discrete metric on the naturals. -/
structure D where
  n : ℕ

noncomputable instance : MetricSpace D where
  dist x y := if x.n = y.n then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x.n = y.n
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases h1 : x.n = y.n <;> by_cases h2 : y.n = z.n <;> by_cases h3 : x.n = z.n <;>
      simp_all
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    have : x.n ≠ y.n := fun e => hne (by cases x; cases y; simp_all)
    simp [this] at h

lemma D_dist (x y : D) : dist x y = if x.n = y.n then 0 else 1 := rfl

instance : DiscreteTopology D := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨1/2, by norm_num, ?_⟩
  intro z hz
  rw [Metric.mem_ball, D_dist] at hz
  have hy' : y = x := hy
  subst hy'
  by_contra hne
  have : z.n ≠ y.n := fun h => hne (by cases z; cases y; simp_all)
  rw [if_neg this] at hz
  norm_num at hz

instance : MeasurableSpace D := ⊤

instance : BorelSpace D := ⟨(borel_eq_top_of_discrete).symm⟩

lemma not_i : ¬ (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] (x₀ : X), KRCompact X x₀) := by
  intro h
  refine key (X := D) ⟨0⟩ (fun n => ⟨n + 1⟩) ?_ ?_ (h D ⟨0⟩)
  · intro n
    rw [D_dist]
    simp
  · intro n m hnm
    rw [D_dist]
    simp [hnm]

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma L2_single (n : ℕ) : ‖(lp.single 2 n (1:ℝ) : L2)‖ = 1 := by
  rw [lp.norm_single (by norm_num)]; simp

lemma L2_sep (n m : ℕ) (h : n ≠ m) :
    1 ≤ ‖(lp.single 2 n (1:ℝ) : L2) - lp.single 2 m (1:ℝ)‖ := by
  have h0 : (lp.single 2 m (1:ℝ) : L2) n = 0 := by
    simp [lp.single_apply, h]
  have h1 : (lp.single 2 n (1:ℝ) : L2) n = 1 := by
    simp [lp.single_apply]
  have := lp.norm_apply_le_norm (p := 2) (by norm_num)
    ((lp.single 2 n (1:ℝ) : L2) - lp.single 2 m (1:ℝ)) n
  have e : ((lp.single 2 n (1:ℝ) : L2) - lp.single 2 m (1:ℝ) : L2) n = 1 := by
    rw [lp.coeFn_sub, Pi.sub_apply, h1, h0]; norm_num
  rw [e] at this
  simpa using this

lemma not_ii_iii : ¬ ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E],
      KRCompact (Metric.closedBall (0 : E) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ∨
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E], KRCompact E 0)) := by
  letI : MeasurableSpace L2 := borel L2
  haveI : BorelSpace L2 := ⟨rfl⟩
  rintro (h | h)
  · refine key (X := Metric.closedBall (0 : L2) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (fun n => ⟨lp.single 2 n (1:ℝ), by simp [L2_single]⟩) ?_ ?_ (h L2)
    · intro n
      simp [Subtype.dist_eq, L2_single]
    · intro n m hnm
      rw [Subtype.dist_eq, dist_eq_norm]
      exact L2_sep n m hnm
  · refine key (X := L2) 0 (fun n => lp.single 2 n (1:ℝ)) ?_ ?_ (h L2)
    · intro n
      simp [dist_eq_norm, L2_single]
    · intro n m hnm
      rw [dist_eq_norm]
      exact L2_sep n m hnm

end Son18

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := by
  rintro (h | h)
  · exact Son18.not_i h
  · exact Son18.not_ii_iii h
