import OMAStatements.S_mo_282661

-- Problem: Uniqueness of a stationary measure for a simple ODE
-- Upstream: formal-conjectures statements/mo-282661.lean:0 (declaration OMA.S_mo_282661.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open MeasureTheory

noncomputable def ysol (x t : ℝ) : ℝ :=
  x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1))

lemma D_pos (x t : ℝ) (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * (Real.exp (2 * t) - 1) := by
  have : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have : 0 ≤ x ^ 2 * (Real.exp (2 * t) - 1) := mul_nonneg (sq_nonneg x) (by linarith)
  linarith

lemma ysol_zero (x : ℝ) : ysol x 0 = x := by simp [ysol]

lemma ysol_deriv (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (ysol x) (ysol x t - ysol x t ^ 3) t := by
  have hD0 := D_pos x t ht
  have hD : HasDerivAt (fun t : ℝ => 1 + x ^ 2 * (Real.exp (2 * t) - 1))
      (x ^ 2 * (Real.exp (2 * t) * 2)) t := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 := (h1.exp).sub_const 1
    have h3 := (h2.const_mul (x ^ 2)).const_add 1
    simpa using h3
  have hs := hD.sqrt hD0.ne'
  have hn : HasDerivAt (fun t : ℝ => x * Real.exp t) (x * Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_mul x
  have hq := hn.div hs (Real.sqrt_pos.2 hD0).ne'
  refine HasDerivAt.congr_deriv (f := ysol x) hq ?_
  have hsq : Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) ^ 2 = 1 + x ^ 2 * (Real.exp (2 * t) - 1) :=
    Real.sq_sqrt hD0.le
  have hpos := Real.sqrt_pos.2 hD0
  set s := Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1))
  have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hy : ysol x t = x * Real.exp t / s := rfl
  rw [hy, he2]
  rw [he2] at hsq
  field_simp

lemma ysol_cont : Continuous (fun x : ℝ => ysol x 1) := by
  unfold ysol
  refine Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_)
  exact (Real.sqrt_pos.2 (D_pos x 1 zero_le_one)).ne'

lemma ysol_one_one : ysol 1 1 = 1 := by
  unfold ysol
  have : (1 : ℝ) + 1 ^ 2 * (Real.exp (2 * 1) - 1) = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, Real.exp_add]; ring
  rw [this, Real.sqrt_sq (Real.exp_pos 1).le]
  simp [(Real.exp_pos 1).ne']

lemma ysol_zero_one : ysol 0 1 = 0 := by simp [ysol]

lemma ysol_two_lt : ysol 2 1 < 2 := by
  unfold ysol
  have hE : 1 < Real.exp 1 := by have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have e2 : Real.exp (2 * 1) = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, Real.exp_add, sq]
  rw [e2]
  have hD : 0 < 1 + (2 : ℝ) ^ 2 * (Real.exp 1 ^ 2 - 1) := by nlinarith
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hD)]
  have : Real.exp 1 < Real.sqrt (1 + (2 : ℝ) ^ 2 * (Real.exp 1 ^ 2 - 1)) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith
  nlinarith

lemma ysol_half_lt : ysol (-1 / 2) 1 < -1 / 2 := by
  unfold ysol
  have hE : 1 < Real.exp 1 := by have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have e2 : Real.exp (2 * 1) = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, Real.exp_add, sq]
  rw [e2]
  have hD : 0 < 1 + (-1 / 2 : ℝ) ^ 2 * (Real.exp 1 ^ 2 - 1) := by nlinarith
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hD)]
  have : Real.sqrt (1 + (-1 / 2 : ℝ) ^ 2 * (Real.exp 1 ^ 2 - 1)) < Real.exp 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨ysol, ysol_zero, fun x t ht => ysol_deriv x t ht, ?_⟩
  intro ε hε
  have hN1 : 0 < -1 / 2 - ysol (-1 / 2) 1 := by linarith [ysol_half_lt]
  have hN2 : 0 < 2 - ysol 2 1 := by linarith [ysol_two_lt]
  set N1 := -1 / 2 - ysol (-1 / 2) 1 with hN1d
  set N2 := 2 - ysol 2 1 with hN2d
  set c := min (ε / 2) (min (N1 / 2) (N2 / 2)) with hcd
  have hc0 : 0 < c := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hc1 : c < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc2 : c < N1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hc3 : c < N2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hg : Continuous (fun x : ℝ => ysol x 1 + c - x) := (ysol_cont.add continuous_const).sub continuous_id
  obtain ⟨a, ha, hga⟩ : ∃ a ∈ Set.Icc (-1 / 2 : ℝ) 0, ysol a 1 + c - a = 0 := by
    have := intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 0) hg.continuousOn
    refine this ⟨?_, ?_⟩
    · show ysol (-1 / 2) 1 + c - (-1 / 2) ≤ 0
      linarith
    · show 0 ≤ ysol 0 1 + c - 0
      rw [ysol_zero_one]; linarith
  obtain ⟨b, hb, hgb⟩ : ∃ b ∈ Set.Icc (1 : ℝ) 2, ysol b 1 + c - b = 0 := by
    have := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hg.continuousOn
    refine this ⟨?_, ?_⟩
    · show ysol 2 1 + c - 2 ≤ 0
      linarith
    · show 0 ≤ ysol 1 1 + c - 1
      rw [ysol_one_one]; linarith
  have hT : Measurable (fun x : ℝ => ysol x 1 + c) := (ysol_cont.add continuous_const).measurable
  refine ⟨c, hc0, hc1, Measure.dirac a, Measure.dirac b, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro h
    have hab : a ≠ b := by
      have h1 := ha.2; have h2 := hb.1
      intro e; rw [e] at h1; linarith
    have := congrArg (fun m : Measure ℝ => m {a}) h
    simp [Measure.dirac_apply' _ (measurableSet_singleton a), hab.symm] at this
  · rw [Measure.map_dirac' hT a]
    congr 1
    linarith
  · rw [Measure.map_dirac' hT b]
    congr 1
    linarith
