import OMAStatements.S_mo_135927
import Mathlib

open MeasureTheory ENNReal

noncomputable def wt (k : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (k + 2)

lemma wt_sum : ∑' i : ℕ × Bool, wt i.1 = 1 := by
  rw [ENNReal.tsum_prod' (f := fun p : ℕ × Bool => wt p.1)]
  simp only [tsum_fintype, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton]
  simp only [wt, pow_add]
  rw [show (∑' k : ℕ, (2⁻¹ ^ k * 2⁻¹ ^ 2 + 2⁻¹ ^ k * 2⁻¹ ^ 2 : ℝ≥0∞)) =
      ∑' k : ℕ, 2⁻¹ ^ k * (2⁻¹ ^ 2 * 2) from by
    refine tsum_congr fun k => ?_; ring]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [ENNReal.one_sub_inv_two, inv_inv]
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (2 : ℝ≥0∞) * (2⁻¹ ^ 2 * 2) = (2 * 2⁻¹) * (2⁻¹ * 2) := by ring
    _ = 1 := by rw [h2, mul_comm 2⁻¹ 2, h2, one_mul]


noncomputable def pmf : PMF (ℕ × Bool) :=
  ⟨fun i => wt i.1, by rw [← wt_sum]; exact ENNReal.summable.hasSum⟩

noncomputable def atom (i : ℕ × Bool) : ℝ := (if i.2 then 1 else -1) / (2 * (i.1 : ℝ) + 1)

noncomputable def X (i : ℕ × Bool) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (atom i)

lemma X_meas : Measurable X := measurable_of_countable X

lemma atom_abs (i : ℕ × Bool) : |atom i| ≤ 1 := by
  unfold atom
  have h1 : (1 : ℝ) ≤ 2 * (i.1 : ℝ) + 1 := by have := (Nat.cast_nonneg i.1 : (0:ℝ) ≤ i.1); linarith
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * (i.1 : ℝ) + 1)]
  rw [div_le_one (by linarith)]
  split_ifs <;> simpa using h1

noncomputable def mu : Measure (EuclideanSpace ℝ (Fin 1)) := pmf.toMeasure.map X

instance : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map X_meas.aemeasurable

lemma mu_support : mu (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0 := by
  unfold mu
  rw [Measure.map_apply X_meas Metric.isClosed_closedBall.measurableSet.compl]
  have : X ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = ∅ := by
    ext i
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_not]
    unfold X
    rw [EuclideanSpace.norm_single, Real.norm_eq_abs]
    exact atom_abs i
  rw [this]; simp

lemma mu_reflect : Measure.map (fun x : EuclideanSpace ℝ (Fin 1) => -x) mu = mu := by
  unfold mu
  rw [Measure.map_map (measurable_neg) X_meas]
  have hg : Measurable (fun i : ℕ × Bool => (i.1, !i.2)) := measurable_of_countable _
  have h1 : (fun x : EuclideanSpace ℝ (Fin 1) => -x) ∘ X = X ∘ (fun i : ℕ × Bool => (i.1, !i.2)) := by
    funext i
    obtain ⟨k, b⟩ := i
    cases b <;> (simp [X, atom]; ext j; by_cases hj : j = 0 <;> simp [hj, neg_div])
  rw [h1, ← Measure.map_map X_meas hg]
  congr 1
  refine Measure.ext_of_singleton ?_
  intro a
  rw [Measure.map_apply hg (measurableSet_singleton a)]
  have : (fun i : ℕ × Bool => (i.1, !i.2)) ⁻¹' {a} = {(a.1, !a.2)} := by
    ext i; obtain ⟨k, b⟩ := i; obtain ⟨k', b'⟩ := a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [← h2]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h2]⟩
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

lemma wt_toReal (k : ℕ) : (wt k).toReal = (1 / 2 : ℝ) ^ (k + 2) := by
  unfold wt
  rw [ENNReal.toReal_pow]
  simp

lemma wt_summable : Summable (fun i : ℕ × Bool => (wt i.1).toReal) := by
  apply ENNReal.summable_toReal
  rw [wt_sum]; exact ENNReal.one_ne_top

lemma term_formula (ξ : OMA.S_mo_135927.Space 1) (i : ℕ × Bool) :
    Real.cos (2 * Real.pi * inner ℝ ξ (X i)) = Real.cos (2 * Real.pi * ξ 0 / (2 * (i.1 : ℝ) + 1)) := by
  unfold X
  rw [EuclideanSpace.inner_single_right]
  obtain ⟨k, b⟩ := i
  cases b
  · simp only [atom, Bool.false_eq_true, if_false]
    rw [← Real.cos_neg]
    congr 1
    simp; ring
  · simp only [atom, if_true]
    congr 1
    simp; ring

lemma transform_formula (ξ : OMA.S_mo_135927.Space 1) :
    OMA.S_mo_135927.transform mu ξ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.cos (2 * Real.pi * ξ 0 / (2 * (k : ℝ) + 1)) := by
  unfold OMA.S_mo_135927.transform mu
  rw [integral_map X_meas.aemeasurable (by fun_prop)]
  have hint : Integrable (fun i : ℕ × Bool => Real.cos (2 * Real.pi * inner ℝ ξ (X i))) pmf.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun i => by simpa using Real.abs_cos_le_one _
  rw [PMF.integral_eq_tsum _ _ hint]
  simp only [smul_eq_mul]
  have hf : ∀ i : ℕ × Bool, (pmf i).toReal * Real.cos (2 * Real.pi * inner ℝ ξ (X i)) =
      (wt i.1).toReal * Real.cos (2 * Real.pi * ξ 0 / (2 * (i.1 : ℝ) + 1)) := by
    intro i; rw [term_formula]; rfl
  simp_rw [hf]
  have hsum : Summable (fun i : ℕ × Bool => (wt i.1).toReal * Real.cos (2 * Real.pi * ξ 0 / (2 * (i.1 : ℝ) + 1))) := by
    refine Summable.of_norm_bounded wt_summable fun i => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.abs_cos_le_one _)
  rw [Summable.tsum_prod' hsum (fun k => (Summable.of_finite))]
  refine tsum_congr fun k => ?_
  rw [tsum_bool]
  simp only [wt_toReal]
  ring

lemma geom_half : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have := tsum_geometric_two
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

lemma geom_summable : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  simp_rw [pow_succ]
  exact (summable_geometric_two).mul_right _

lemma cos_ne_neg_one (t : ℝ) : ∃ k : ℕ, Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1)) ≠ -1 := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ k : ℕ, ∃ n : ℤ, 2 * t = (2 * (k : ℝ) + 1) * (2 * n - 1) := by
    intro k
    have h := hcon k
    have h2 : Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1) + Real.pi) = 1 := by
      rw [Real.cos_add_pi, h]; norm_num
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h2
    refine ⟨n, ?_⟩
    have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hpi := Real.pi_pos
    field_simp at hn
    nlinarith [hn, hpi]
  obtain ⟨n0, h0⟩ := key 0
  simp at h0
  obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = 2 * n0 - 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = N.natAbs := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := key a
  have hN : (2 * t : ℝ) = (N : ℝ) := by rw [h0, hNdef]; push_cast; ring
  rw [hN] at hn
  have hz : N = (2 * (a : ℤ) + 1) * (2 * n - 1) := by
    exact_mod_cast hn
  have hcases := Int.natAbs_eq N
  rw [← ha] at hcases
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hNne : N ≠ 0 := by omega
  rcases hcases with h | h <;>
  rcases le_or_gt n 0 with hn' | hn' <;> nlinarith

noncomputable def Phi (t : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1))

lemma phi_summable (t : ℝ) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1)) + 1)) := by
  refine Summable.of_norm_bounded (geom_summable.mul_left 2) fun k => ?_
  have h1 := Real.cos_le_one (2 * Real.pi * t / (2 * (k : ℝ) + 1))
  have h2 := Real.neg_one_le_cos (2 * Real.pi * t / (2 * (k : ℝ) + 1))
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (by linarith))]
  nlinarith

lemma phi_add_one (t : ℝ) :
    Phi t + 1 = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1)) + 1) := by
  unfold Phi
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1))) := by
    refine Summable.of_norm_bounded geom_summable fun k => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have e := Summable.tsum_add hs geom_summable
  rw [geom_half] at e
  rw [← e]
  exact tsum_congr fun k => by ring

lemma phi_gt (t : ℝ) : -1 < Phi t := by
  have h := phi_add_one t
  have hpos : 0 < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1)) + 1) := by
    obtain ⟨k, hk⟩ := cos_ne_neg_one t
    refine (phi_summable t).tsum_pos (fun i => ?_) k ?_
    · have := Real.neg_one_le_cos (2 * Real.pi * t / (2 * (i : ℝ) + 1))
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) := by positivity
      exact mul_nonneg this.le (by linarith)
    · have h1 := Real.neg_one_le_cos (2 * Real.pi * t / (2 * (k : ℝ) + 1))
      have h2 : -1 < Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1)) := lt_of_le_of_ne h1 (Ne.symm hk)
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      exact mul_pos this (by linarith)
  linarith

lemma cos_at_prod (K k : ℕ) (hk : k ≤ K) :
    Real.cos (2 * Real.pi * (((∏ j ∈ Finset.range (K + 1), (2 * j + 1) : ℕ) : ℝ) / 2) /
      (2 * (k : ℝ) + 1)) = -1 := by
  have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hM := Finset.mul_prod_erase (Finset.range (K + 1)) (fun j => 2 * j + 1) hmem
  set q : ℕ := ∏ j ∈ (Finset.range (K + 1)).erase k, (2 * j + 1) with hq
  have hodd : Odd q := by
    refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one ?_
    intro j _
    exact ⟨j, rfl⟩
  have hMq : ((∏ j ∈ Finset.range (K + 1), (2 * j + 1) : ℕ) : ℝ) = (2 * (k : ℝ) + 1) * q := by
    rw [← hM]; push_cast; ring
  rw [hMq]
  have hk' : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have : 2 * Real.pi * ((2 * (k : ℝ) + 1) * (q : ℝ) / 2) / (2 * (k : ℝ) + 1) = (q : ℝ) * Real.pi := by
    field_simp
  rw [this, Real.cos_nat_mul_pi, hodd.neg_one_pow]

lemma phi_lt (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, Phi t < -1 + ε := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨((∏ j ∈ Finset.range (K + 1), (2 * j + 1) : ℕ) : ℝ) / 2, ?_⟩
  set t : ℝ := ((∏ j ∈ Finset.range (K + 1), (2 * j + 1) : ℕ) : ℝ) / 2 with ht
  have h := phi_add_one t
  set h' : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * (Real.cos (2 * Real.pi * t / (2 * (k : ℝ) + 1)) + 1) with hh'
  have hs := phi_summable t
  have hsplit := hs.sum_add_tsum_nat_add (K + 1)
  have hzero : ∑ i ∈ Finset.range (K + 1), h' i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := cos_at_prod K i (by have := Finset.mem_range.mp hi; omega)
    simp only [hh', ht, this]; ring
  have hbound : ∑' i : ℕ, h' (i + (K + 1)) ≤ (1 / 2 : ℝ) ^ K := by
    have hg : Summable (fun i : ℕ => 2 * ((1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (i + 1))) :=
      (geom_summable.mul_left _).mul_left _
    calc ∑' i : ℕ, h' (i + (K + 1)) ≤ ∑' i : ℕ, 2 * ((1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (i + 1)) := by
          refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff (K + 1)).mpr hs) hg
          have h1 := Real.cos_le_one (2 * Real.pi * t / (2 * ((i + (K + 1) : ℕ) : ℝ) + 1))
          have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + (K + 1) + 1) := by positivity
          have e : (1 / 2 : ℝ) ^ (i + (K + 1) + 1) = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (i + 1) := by
            rw [← pow_add]; congr 1; ring
          simp only [hh']
          rw [e] at hp ⊢
          nlinarith
      _ = (1 / 2 : ℝ) ^ K := by
          rw [tsum_mul_left, tsum_mul_left, geom_half]
          rw [pow_succ]; ring
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  obtain ⟨ξ, hξ⟩ := h 1 (Metric.closedBall 0 1) (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
    (fun x => by simp [norm_neg]) mu mu_support mu_reflect
  have h1 := phi_gt (ξ 0)
  obtain ⟨t, ht⟩ := phi_lt (Phi (ξ 0) + 1) (by linarith)
  have h2 := hξ (EuclideanSpace.single 0 t)
  have e1 : OMA.S_mo_135927.transform mu ξ = Phi (ξ 0) := transform_formula ξ
  have e2 : OMA.S_mo_135927.transform mu (EuclideanSpace.single 0 t) = Phi t := by
    rw [transform_formula]; simp [Phi]
  rw [e1, e2] at h2
  linarith
