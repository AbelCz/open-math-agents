import OMAStatements.S_mo_82118
import Mathlib

open OMA.S_mo_82118 MeasureTheory
open scoped NNReal

lemma son18_resp (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    |response second r γ m| ≤ 1 := by
  unfold response
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, if_false]
    set z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) with hz
    have hmpos : (0 : ℝ) < m := by positivity
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) := by
      apply Real.one_le_rpow (by norm_num)
      positivity
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 := by
      rw [hz, Real.exp_le_one_iff]
      have : 0 ≤ ((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ := div_nonneg (by linarith) hγ.le
      linarith [neg_div γ ((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1)]
    set w := (m : ℝ) / ((m : ℝ) + 1) with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 1 := by rw [hw, div_le_one (by positivity)]; linarith
    cases second
    · simp only [Bool.false_eq_true, if_false]
      rw [abs_of_nonneg (by positivity)]
      calc w * z ≤ 1 * 1 := mul_le_mul hw1 hz1 hz0.le (by norm_num)
        _ = 1 := by norm_num
    · simp only [if_true]
      have hzm : z ^ m = z ^ (m - 1) * z := by
        rw [← pow_succ]; congr 1; omega
      have hp0 : 0 < z ^ (m - 1) := by positivity
      have hp1 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0.le hz1
      rw [hzm]
      have h3 : 0 ≤ z ^ (m - 1) - z ^ (m - 1) * z := by nlinarith
      have h4 : z ^ (m - 1) - z ^ (m - 1) * z ≤ 1 := by nlinarith
      rw [abs_of_nonneg (by positivity)]
      calc w * (z ^ (m - 1) - z ^ (m - 1) * z) ≤ 1 * 1 := mul_le_mul hw1 h4 h3 (by norm_num)
        _ = 1 := by norm_num

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A E
  have hE : E = ∑ m, weight n p hp m * response second r γ m := by
    show ∫ m, response second r γ m ∂(PMF.binomial p hp n).toMeasure = _
    rw [PMF.integral_eq_sum]
    simp [weight, smul_eq_mul]
  refine ⟨hE, ?_⟩
  rw [hE, ← Finset.sum_sdiff (Finset.subset_univ A)]
  rw [add_sub_cancel_right, Finset.compl_eq_univ_sdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  have hw : 0 ≤ weight n p hp m := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hw]
  calc weight n p hp m * |response second r γ ↑m| ≤ weight n p hp m * 1 :=
        mul_le_mul_of_nonneg_left (son18_resp second r γ hr hγ _) hw
    _ = weight n p hp m := mul_one _
