import OMAStatements.S_mo_459313

open MeasureTheory OMA.S_mo_459313
open scoped ENNReal

lemma son52_cont (n : ℕ) (σ : ℝ) : Continuous (fun x : Fin n → Phase => endpoint σ x) := by
  unfold endpoint direction
  fun_prop

lemma son52_meas (n : ℕ) (σ ε : ℝ) : MeasurableSet (nearBoth σ ε : Set (Fin n → Phase)) := by
  unfold nearBoth
  apply MeasurableSet.inter
  · exact (isOpen_lt (continuous_norm.comp (son52_cont n σ)) continuous_const).measurableSet
  · exact (isOpen_lt (continuous_norm.comp (son52_cont n (1 - σ))) continuous_const).measurableSet

lemma son52_diff (n : ℕ) (σ : ℝ) (x : Fin (n + 1) → Phase) (a b : Phase) :
    endpoint σ (x + Pi.single 0 a) - endpoint σ (x + Pi.single 0 b)
      = direction (x 0 + a) - direction (x 0 + b) := by
  unfold endpoint
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [← smul_sub]
  · intro i _ hi
    simp [hi]
  · simp

lemma son52_norm_diff (x a b : Phase) :
    ‖direction (x + a) - direction (x + b)‖ = ‖direction a - direction b‖ := by
  unfold direction
  rw [AddCircle.toCircle_add, AddCircle.toCircle_add]
  simp only [Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  have H : ∀ (n : ℕ) (σ ε : ℝ) (S : Finset Phase),
      (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖) →
      (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
    intro n σ ε S hS
    have hmeas : ∀ a : Phase, MeasurableSet ((fun x : Fin (n + 1) → Phase => x + Pi.single 0 a) ⁻¹'
        (nearBoth σ ε)) := fun a =>
      (measurable_id.add_const _) (son52_meas (n + 1) σ ε)
    have hdisj : (↑S : Set Phase).PairwiseDisjoint (fun a : Phase =>
        (fun x : Fin (n + 1) → Phase => x + Pi.single 0 a) ⁻¹' (nearBoth σ ε)) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      have h1 := hS ha hb hab
      have hxa' : ‖endpoint σ (x + Pi.single 0 a)‖ < ε := hxa.1
      have hxb' : ‖endpoint σ (x + Pi.single 0 b)‖ < ε := hxb.1
      have h2 := norm_sub_le (endpoint σ (x + Pi.single 0 a)) (endpoint σ (x + Pi.single 0 b))
      rw [son52_diff, son52_norm_diff] at h2
      linarith
    have hinv : (phases (n + 1)).IsAddRightInvariant := by unfold phases; infer_instance
    have hprob : IsProbabilityMeasure (phases (n + 1)) := by unfold phases; infer_instance
    calc (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε)
        = ∑ a ∈ S, phases (n + 1) ((fun x : Fin (n + 1) → Phase => x + Pi.single 0 a) ⁻¹'
            (nearBoth σ ε)) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [measure_preimage_add_right]; simp
      _ = phases (n + 1) (⋃ a ∈ S, (fun x : Fin (n + 1) → Phase => x + Pi.single 0 a) ⁻¹'
            (nearBoth σ ε)) := by
          have e := measure_biUnion_finset (μ := phases (n + 1)) hdisj (fun a _ => hmeas a)
          exact e.symm
      _ ≤ 1 := prob_le_one
  refine ⟨H, ?_⟩
  intro n σ ε hε
  have hne : (0 : Phase) ≠ ((1 / 2 : ℝ) : Phase) := by
    intro h
    rw [eq_comm, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    simp at hk
    rcases le_or_gt k 0 with h0 | h0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [hk] at this; norm_num at this
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
      rw [hk] at this; norm_num at this
  have hd : ‖direction 0 - direction ((1 / 2 : ℝ) : Phase)‖ = 2 := by
    unfold direction
    rw [AddCircle.toCircle_apply_mk]
    simp
    have : 2 * (Real.pi : ℂ) * 2⁻¹ * Complex.I = Real.pi * Complex.I := by ring
    rw [this, Complex.exp_pi_mul_I]
    norm_num
  have h2 := H n σ ε {0, ((1 / 2 : ℝ) : Phase)} (by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [hd]; linarith
    · rw [norm_sub_rev, hd]; linarith
    · exact absurd rfl hab)
  rw [Finset.card_pair hne] at h2
  rw [one_div]
  rw [ENNReal.le_inv_iff_mul_le]
  simpa [mul_comm] using h2
