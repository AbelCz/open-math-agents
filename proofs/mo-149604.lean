import OMAStatements.S_mo_149604
import Mathlib

open scoped Interval Nat
open Finset

namespace Fab3
open OMA.S_mo_149604

noncomputable def G (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range (k + 1), x ^ j / (j ! : ℝ)

noncomputable def T (k : ℕ) (t : ℝ) : ℝ := 1 - Real.exp (-t) * ∑ j ∈ range k, t ^ j / (j ! : ℝ)

theorem hasDeriv_G (k : ℕ) : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-x) * G k x)
    (-(Real.exp (-x) * x ^ k / (k ! : ℝ))) x := by
  induction k with
  | zero =>
    intro x
    have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have e : (fun x : ℝ => Real.exp (-x) * G 0 x) = fun x => Real.exp (-x) := by
      funext y; simp [G]
    rw [e]
    simpa using ha
  | succ k ih =>
    intro x
    have h1 := ih x
    have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hb : HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1) ! : ℝ))
        (((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1) ! : ℝ)) x := by
      simpa using (hasDerivAt_pow (k + 1) x).div_const _
    have h3 := h1.add (ha.mul hb)
    have e : (fun x : ℝ => Real.exp (-x) * G (k + 1) x) =
        (fun x => Real.exp (-x) * G k x) +
          (fun x => Real.exp (-x)) * (fun x => x ^ (k + 1) / ((k + 1) ! : ℝ)) := by
      funext y
      simp only [G, Pi.add_apply, Pi.mul_apply]
      rw [sum_range_succ _ (k + 1)]
      ring
    have hk : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
    have hk1 : (((k + 1) ! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have ed : -(Real.exp (-x) * x ^ (k + 1) / ((k + 1) ! : ℝ)) =
        -(Real.exp (-x) * x ^ k / (k ! : ℝ)) +
          (-Real.exp (-x) * (x ^ (k + 1) / ((k + 1) ! : ℝ)) +
            Real.exp (-x) * (((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1) ! : ℝ))) := by
      rw [hk1]
      push_cast
      field_simp
      ring
    rw [e, ed]
    exact h3

theorem G_zero (k : ℕ) : G k 0 = 1 := by
  unfold G
  rw [sum_range_succ']
  simp

theorem P_eq (k : ℕ) (t : ℝ) : P k t = T k t := by
  cases k with
  | zero => simp [P, T]
  | succ k =>
    have hk : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
    have hint : ∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ k =
        (k ! : ℝ) * (1 - Real.exp (-t) * G k t) := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x => -((k ! : ℝ) * (Real.exp (-x) * G k x)))
            (Real.exp (-x) * x ^ k) x := by
        intro x _
        have h : HasDerivAt (fun x => -((k ! : ℝ) * (Real.exp (-x) * G k x)))
            (-((k ! : ℝ) * (-(Real.exp (-x) * x ^ k / (k ! : ℝ))))) x :=
          ((hasDeriv_G k x).const_mul (k ! : ℝ)).neg
        have e : -((k ! : ℝ) * (-(Real.exp (-x) * x ^ k / (k ! : ℝ)))) =
            Real.exp (-x) * x ^ k := by
          rw [mul_neg, neg_neg, mul_div_assoc', mul_div_cancel_left₀ _ hk]
        rw [e] at h; exact h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x) * x ^ k).intervalIntegrable _ _)]
      rw [G_zero]
      simp
      ring
    show (∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ k) / Real.Gamma ((k : ℝ) + 1) = T (k + 1) t
    rw [hint, Real.Gamma_nat_eq_factorial, T, G]
    field_simp

theorem T_le_one {k : ℕ} {t : ℝ} (ht : 0 ≤ t) : T k t ≤ 1 := by
  unfold T
  have : 0 ≤ Real.exp (-t) * ∑ j ∈ range k, t ^ j / (j ! : ℝ) :=
    mul_nonneg (Real.exp_pos _).le (sum_nonneg fun j _ => by positivity)
  linarith

theorem T_nonneg {k : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ T k t := by
  unfold T
  have h := Real.sum_le_exp_of_nonneg ht k
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have : Real.exp (-t) * ∑ j ∈ range k, t ^ j / (j ! : ℝ) ≤ Real.exp (-t) * Real.exp t :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  linarith

theorem T_anti {k m : ℕ} {t : ℝ} (ht : 0 ≤ t) (hkm : k ≤ m) : T m t ≤ T k t := by
  unfold T
  have h : ∑ j ∈ range k, t ^ j / (j ! : ℝ) ≤ ∑ j ∈ range m, t ^ j / (j ! : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hkm) (fun j _ _ => by positivity)
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le
  linarith

theorem T_lower {m : ℕ} {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ T m t := by
  unfold T
  have hrm : 0 < r ^ m := pow_pos hr m
  have h1 : ∑ j ∈ range m, t ^ j / (j ! : ℝ) ≤ ∑ j ∈ range m, (t * r) ^ j / (j ! : ℝ) / r ^ m := by
    refine sum_le_sum fun j hj => ?_
    have hjm : j ≤ m := (mem_range.mp hj).le
    rw [le_div_iff₀ hrm, mul_pow]
    have hp : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hjm
    have h0 : 0 ≤ t ^ j / (j ! : ℝ) := by positivity
    calc t ^ j / (j ! : ℝ) * r ^ m ≤ t ^ j / (j ! : ℝ) * r ^ j :=
          mul_le_mul_of_nonneg_left hp h0
      _ = t ^ j * r ^ j / (j ! : ℝ) := by ring
  have h2 : ∑ j ∈ range m, (t * r) ^ j / (j ! : ℝ) / r ^ m ≤ Real.exp (t * r) / r ^ m := by
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (Real.sum_le_exp_of_nonneg (mul_nonneg ht hr.le) m) hrm.le
  have h3 : Real.exp (-t) * (Real.exp (t * r) / r ^ m) = Real.exp (t * (r - 1)) / r ^ m := by
    rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (-t)).le
  linarith

theorem T_upper {m : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    T (m + 1) t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have hs0 : 0 < s := by linarith
  have hsm : 0 < s ^ (m + 1) := pow_pos hs0 _
  have hsum : HasSum (fun n : ℕ => t ^ n / (n ! : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have hbound : ∀ N : ℕ, ∑ j ∈ range N, t ^ j / (j ! : ℝ) ≤
      ∑ j ∈ range (m + 1), t ^ j / (j ! : ℝ) + Real.exp (t * s) / s ^ (m + 1) := by
    intro N
    rw [← sum_filter_add_sum_filter_not (range N) (fun j => j < m + 1)]
    have ha : ∑ j ∈ (range N).filter (fun j => j < m + 1), t ^ j / (j ! : ℝ) ≤
        ∑ j ∈ range (m + 1), t ^ j / (j ! : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by positivity)
      exact mem_range.mpr (mem_filter.mp hj).2
    have hb : ∑ j ∈ (range N).filter (fun j => ¬ j < m + 1), t ^ j / (j ! : ℝ) ≤
        Real.exp (t * s) / s ^ (m + 1) := by
      calc ∑ j ∈ (range N).filter (fun j => ¬ j < m + 1), t ^ j / (j ! : ℝ)
          ≤ ∑ j ∈ (range N).filter (fun j => ¬ j < m + 1),
              (t * s) ^ j / (j ! : ℝ) / s ^ (m + 1) := by
            refine sum_le_sum fun j hj => ?_
            have hjm : m + 1 ≤ j := not_lt.mp (mem_filter.mp hj).2
            rw [le_div_iff₀ hsm, mul_pow]
            have hp : s ^ (m + 1) ≤ s ^ j := pow_le_pow_right₀ hs hjm
            have h0 : 0 ≤ t ^ j / (j ! : ℝ) := by positivity
            calc t ^ j / (j ! : ℝ) * s ^ (m + 1) ≤ t ^ j / (j ! : ℝ) * s ^ j :=
                  mul_le_mul_of_nonneg_left hp h0
              _ = t ^ j * s ^ j / (j ! : ℝ) := by ring
        _ ≤ ∑ j ∈ range N, (t * s) ^ j / (j ! : ℝ) / s ^ (m + 1) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => by positivity)
        _ ≤ Real.exp (t * s) / s ^ (m + 1) := by
            rw [← sum_div]
            exact div_le_div_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (mul_nonneg ht hs0.le) N) hsm.le
    linarith
  have hle : Real.exp t ≤
      ∑ j ∈ range (m + 1), t ^ j / (j ! : ℝ) + Real.exp (t * s) / s ^ (m + 1) :=
    le_of_tendsto' hsum.tendsto_sum_nat hbound
  unfold T
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-t) * (Real.exp (t * s) / s ^ (m + 1)) =
      Real.exp (t * (s - 1)) / s ^ (m + 1) := by
    rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-t)).le
  rw [mul_add, he, h3] at this
  linarith

theorem S_eq (n : ℕ) (a t : ℝ) :
    S n a t = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a ^ k * T k t := by
  unfold S
  exact sum_congr rfl fun k _ => by rw [P_eq]

theorem binom_total (n : ℕ) (a : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * a ^ k = (1 + a) ^ n := by
  rw [add_comm (1 : ℝ) a, add_pow]
  exact sum_congr rfl fun k _ => by simp; ring

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a t _
    rw [Fab3.S_eq]; rfl
  · have he1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hlo : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hhi : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    have hx1 : (0.35 : ℝ) < Real.exp (-1) := by nlinarith
    have hx2 : Real.exp (-1) < 0.38 := by nlinarith
    constructor
    · rw [Fab3.S_eq]
      simp [Finset.sum_range_succ, Finset.sum_filter, Fab3.T, OMA.S_mo_149604.binomCut]
      norm_num
      linarith
    · rw [Fab3.S_eq]
      simp [Finset.sum_range_succ, Finset.sum_filter, Fab3.T, OMA.S_mo_149604.binomCut]
      norm_num
      linarith
  · intro n m a t r s ha ht hr hr1 hs
    have ht0 : 0 ≤ t := ht.le
    have hc : ∀ k : ℕ, 0 ≤ (n.choose k : ℝ) * a ^ k := fun k => by positivity
    rw [Fab3.S_eq]
    have hcut0 : 0 ≤ OMA.S_mo_149604.binomCut n m a := Finset.sum_nonneg fun k _ => hc k
    constructor
    · calc (1 - Real.exp (t * (r - 1)) / r ^ m) * OMA.S_mo_149604.binomCut n m a
          ≤ Fab3.T m t * OMA.S_mo_149604.binomCut n m a :=
            mul_le_mul_of_nonneg_right (Fab3.T_lower ht0 hr hr1) hcut0
        _ = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
              (n.choose k : ℝ) * a ^ k * Fab3.T m t := by
            rw [OMA.S_mo_149604.binomCut, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
              (n.choose k : ℝ) * a ^ k * Fab3.T k t :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (Fab3.T_anti ht0 (Finset.mem_filter.mp hk).2) (hc k)
        _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k * Fab3.T k t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => mul_nonneg (hc k) (Fab3.T_nonneg ht0))
    · have hrest : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k = (1 + a) ^ n - OMA.S_mo_149604.binomCut n m a := by
        rw [← Fab3.binom_total, OMA.S_mo_149604.binomCut,
          ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)]
        ring
      have hrest0 : 0 ≤ (1 + a) ^ n - OMA.S_mo_149604.binomCut n m a := by
        rw [← hrest]; exact Finset.sum_nonneg fun k _ => hc k
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)]
      have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
          (n.choose k : ℝ) * a ^ k * Fab3.T k t ≤ OMA.S_mo_149604.binomCut n m a := by
        rw [OMA.S_mo_149604.binomCut]
        exact Finset.sum_le_sum fun k _ => by
          have := mul_le_mul_of_nonneg_left (Fab3.T_le_one (k := k) ht0) (hc k)
          linarith
      have h2 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
          (n.choose k : ℝ) * a ^ k * Fab3.T k t ≤
          Real.exp (t * (s - 1)) / s ^ (m + 1) *
            ((1 + a) ^ n - OMA.S_mo_149604.binomCut n m a) := by
        calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
              (n.choose k : ℝ) * a ^ k * Fab3.T k t
            ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
              (n.choose k : ℝ) * a ^ k * Fab3.T (m + 1) t :=
              Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                (Fab3.T_anti ht0 (by have := (Finset.mem_filter.mp hk).2; omega)) (hc k)
          _ = Fab3.T (m + 1) t * ((1 + a) ^ n - OMA.S_mo_149604.binomCut n m a) := by
              rw [← hrest, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (Fab3.T_upper ht0 hs) hrest0
      linarith
