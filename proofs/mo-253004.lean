import OMAStatements.S_mo_253004
import Mathlib

open MeasureTheory

namespace Son253004
open OMA.S_mo_253004

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

lemma bump_test : IsTest bump :=
  ⟨bump.contDiff, bump.hasCompactSupport⟩

lemma test_diff {φ : ℝ → ℝ} (h : IsTest φ) : Differentiable ℝ φ :=
  h.1.differentiable (by simp)

lemma test_deriv {φ : ℝ → ℝ} (h : IsTest φ) : IsTest (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.1 h.1).2, h.2.deriv⟩

lemma int_deriv {φ : ℝ → ℝ} (h : IsTest φ) : ∫ x, deriv φ x = 0 := by
  refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (test_diff h x).hasDerivAt) ?_ ?_
  · exact (test_deriv h).1.continuous.integrable_of_hasCompactSupport (test_deriv h).2
  · exact h.1.continuous.integrable_of_hasCompactSupport h.2

noncomputable def osc (m : ℝ) (x : ℝ) : ℝ := bump x * (Real.sin (m * x) / m)

lemma osc_test (m : ℝ) : IsTest (osc m) := by
  refine ⟨?_, ?_⟩
  · exact bump_test.1.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const m)
  · exact bump_test.2.mul_right

lemma osc_deriv (m : ℝ) (hm : m ≠ 0) : deriv (osc m) 0 = 1 := by
  have h1 : HasDerivAt (fun x => Real.sin (m * x) / m) 1 0 := by
    have := ((Real.hasDerivAt_sin (m * 0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul m)).div_const m
    simpa [hm] using this
  have h2 := (test_diff bump_test 0).hasDerivAt.mul h1
  have : bump 0 = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have h3 : HasDerivAt (fun x => bump x * (Real.sin (m * x) / m))
      (deriv bump 0 * (Real.sin (m * 0) / m) + bump 0 * 1) 0 := h2
  unfold osc
  rw [h3.deriv]
  simp [this]

lemma osc_bound (m : ℝ) (hm : 0 < m) (x : ℝ) : ‖osc m x‖ ≤ 1 / m := by
  unfold osc
  rw [norm_mul, norm_div]
  have hb : ‖bump x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]; exact bump.le_one
  have hs : ‖Real.sin (m * x)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hmm : ‖m‖ = m := by rw [Real.norm_eq_abs, abs_of_pos hm]
  rw [hmm]
  calc ‖bump x‖ * (‖Real.sin (m * x)‖ / m) ≤ 1 * (1 / m) := by
        apply mul_le_mul hb _ (by positivity) (by norm_num)
        exact div_le_div_of_nonneg_right hs hm.le
    _ = 1 / m := one_mul _

lemma osc_zero (m : ℝ) (x : ℝ) (hx : x ∉ Set.Icc (-2 : ℝ) 2) : osc m x = 0 := by
  have : bump x = 0 := by
    apply bump.zero_of_le_dist (c := (0:ℝ))
    simp only [dist_zero_right, Real.norm_eq_abs]
    show (2:ℝ) ≤ |x|
    by_contra h
    push Not at h
    exact hx ⟨by linarith [abs_lt.1 h], by linarith [abs_lt.1 h]⟩
  simp [osc, this]

lemma no_order_zero : ¬ ∃ p q : Measure ℝ, IsLocallyFiniteMeasure p ∧ IsLocallyFiniteMeasure q ∧
    ∀ φ, IsTest φ → pair p q φ = -(deriv φ 0) := by
  rintro ⟨p, q, hp, hq, h⟩
  set C := p.real (Set.Icc (-2 : ℝ) 2) + q.real (Set.Icc (-2 : ℝ) 2) with hC
  have hC0 : 0 ≤ C := by positivity
  set m := C + 1 with hm
  have hm0 : 0 < m := by linarith
  have key := h (osc m) (osc_test m)
  rw [osc_deriv m hm0.ne'] at key
  have bnd : ∀ r : Measure ℝ, IsLocallyFiniteMeasure r →
      ‖∫ x, osc m x ∂r‖ ≤ 1 / m * r.real (Set.Icc (-2 : ℝ) 2) := by
    intro r hr
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2 : ℝ) 2)
      (fun x hx => osc_zero m x hx)]
    exact norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top)
      (fun x _ => osc_bound m hm0 x)
  have b1 := bnd p hp
  have b2 := bnd q hq
  unfold pair at key
  have : ‖∫ x, osc m x ∂p - ∫ x, osc m x ∂q‖ ≤ 1 / m * C := by
    calc _ ≤ ‖∫ x, osc m x ∂p‖ + ‖∫ x, osc m x ∂q‖ := norm_sub_le _ _
      _ ≤ _ := by rw [hC]; linarith
  rw [key, norm_neg, norm_one] at this
  have h3 : 1 / m * C < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hm0]; linarith
  linarith

noncomputable def mk (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : Rep where
  n := 1
  pos := fun k => if k = 1 then μ else 0
  neg := fun _ => 0
  pos_lf := fun k => by split_ifs <;> infer_instance
  neg_lf := fun _ => inferInstance

lemma act_mk (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (φ : ℝ → ℝ) :
    (mk μ).act φ = -∫ x, deriv φ x ∂μ := by
  simp [Rep.act, Finset.sum_range_succ, pair, mk, iteratedDeriv_one]

lemma int_dv {φ : ℝ → ℝ} (h : IsTest φ) :
    ∫ x, deriv φ x ∂(Measure.dirac (0 : ℝ) + volume) = deriv φ 0 := by
  have hc := (test_deriv h).1.continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := Measure.dirac (0 : ℝ)) (test_deriv h).2
  have hv := hc.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) (test_deriv h).2
  rw [integral_add_measure hi hv, int_deriv h, integral_dirac]
  simp

lemma int_dd {φ : ℝ → ℝ} (h : IsTest φ) :
    ∫ x, deriv φ x ∂(Measure.dirac (0 : ℝ)) = deriv φ 0 := by
  rw [integral_dirac]

lemma pos_lemma {R' : Rep} (hn : R'.n = 0) (φ : ℝ → ℝ) :
    R'.act φ = pair (R'.pos 0) (R'.neg 0) φ := by
  simp [Rep.act, hn]

lemma minord (R : Rep) (hn : R.n = 1) (hR : ∀ φ, IsTest φ → R.act φ = -(deriv φ 0)) :
    MinimalOrder R := by
  intro R'' hS
  by_contra hlt
  have hn0 : R''.n = 0 := by omega
  refine no_order_zero ⟨R''.pos 0, R''.neg 0, R''.pos_lf 0, R''.neg_lf 0, fun φ hφ => ?_⟩
  have := hS φ hφ
  rw [pos_lemma hn0] at this
  rw [this, hR φ hφ]

lemma summ (R : Rep) (hn : R.n = 1)
    (hp : ∀ φ, IsTest φ → (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ) =
      -(deriv φ 0)) : SummandsMinimal R := by
  intro k hk1 hk
  have : k = 1 := by omega
  subst this
  rintro ⟨j, p, q, hj, hp', hq', hφ⟩
  have : j = 0 := by omega
  subst this
  refine no_order_zero ⟨p, q, hp', hq', fun φ hφ' => ?_⟩
  have := hφ φ hφ'
  simp only [iteratedDeriv_zero, pow_zero, one_mul] at this
  rw [← this]
  exact hp φ hφ'

lemma summ_mk (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (φ : ℝ → ℝ) :
    (-1 : ℝ) ^ 1 * pair ((mk μ).pos 1) ((mk μ).neg 1) (iteratedDeriv 1 φ) =
      -∫ x, deriv φ x ∂μ := by
  simp [pair, mk, iteratedDeriv_one]

end Son253004

open Son253004 OMA.S_mo_253004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro h
  haveI : IsLocallyFiniteMeasure (Measure.dirac (0:ℝ) + volume) := by
    haveI : IsFiniteMeasureOnCompacts (Measure.dirac (0:ℝ) + volume) :=
      ⟨fun K hK => by
        rw [Measure.add_apply]
        exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, hK.measure_lt_top⟩⟩
    infer_instance
  have hR : ∀ φ, IsTest φ → (mk (Measure.dirac (0:ℝ) + volume)).act φ = -(deriv φ 0) :=
    fun φ hφ => by rw [act_mk, int_dv hφ]
  have hR' : ∀ φ, IsTest φ → (mk (Measure.dirac (0:ℝ))).act φ = -(deriv φ 0) :=
    fun φ hφ => by rw [act_mk, int_dd hφ]
  have key := h (mk (Measure.dirac (0:ℝ) + volume)) (mk (Measure.dirac (0:ℝ)))
    (minord _ rfl hR)
    (summ _ rfl fun φ hφ => by rw [summ_mk, int_dv hφ])
    (minord _ rfl hR')
    (summ _ rfl fun φ hφ => by rw [summ_mk, int_dd hφ])
    (fun φ hφ => by rw [hR φ hφ, hR' φ hφ]) 1 le_rfl bump bump_test
  have hc := bump_test.1.continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := Measure.dirac (0 : ℝ)) bump_test.2
  have hv := hc.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) bump_test.2
  have hpos : 0 < ∫ x, bump x := by
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) bump_test.2
      (fun x => bump.nonneg) ?_
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
    exact one_ne_zero
  simp only [pair, mk, if_true] at key
  rw [integral_add_measure hi hv] at key
  simp at key
  linarith
