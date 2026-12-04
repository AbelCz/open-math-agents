import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction

lemma partA (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = if 1 ≤ N then 1 else 0 := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  have h1 : ∀ n ∈ Finset.Ioc 0 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ)
      = ∑ m ∈ Finset.Ioc 0 N, if n ∣ m then (moebius n : ℤ) else 0 := by
    intro n _
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ m ∈ Finset.Ioc 0 N, (∑ n ∈ Finset.Ioc 0 N, if n ∣ m then (moebius n : ℤ) else 0)
      = if m = 1 then 1 else 0 := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [← Finset.sum_filter]
    have h3 : (Finset.Ioc 0 N).filter (fun n => n ∣ m) = m.divisors := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        have := Nat.le_of_dvd hm.1 h
        have := Nat.pos_of_dvd_of_pos h hm.1
        exact ⟨⟨by omega, by omega⟩, h⟩
    rw [h3, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  simp only [Finset.mem_Ioc]
  by_cases h : 1 ≤ N
  · simp [h]
  · have : ¬ (0 < 1 ∧ 1 ≤ N) := fun hh => h hh.2
    simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hA : ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 := by
    rw [partA, if_pos hN]
  refine ⟨hA, ?_⟩
  set S : ℝ := ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) with hS
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ) * N
      = ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ)
        + ((moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn.1
      exact this.ne'
    have h : (N : ℝ) = n * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N n).symm
    have h' : ((moebius n : ℤ) : ℝ) / (n : ℝ) * (n * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ))
      = ((moebius n : ℤ) : ℝ) * ((N / n : ℕ) : ℝ)
        + ((moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / n := by
      field_simp
    rw [← h'] 
    congr 1
  have hsum : S * N = 1 + ∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / n := by
    rw [hS, Finset.sum_mul, Finset.sum_congr rfl key, Finset.sum_add_distrib]
    congr 1
    have := congrArg (fun z : ℤ => (z : ℝ)) hA
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at this
    exact this
  have hbound : |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / n|
      ≤ (N : ℝ) - 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        |((moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / n| ≤ 1 - (if n = N then (1 : ℝ) else 0) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
      have hmu : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast abs_moebius_le_one (n := n)
      by_cases hnN : n = N
      · subst hnN
        simp
      · rw [if_neg hnN, sub_zero, abs_div, abs_mul, abs_of_pos hnpos, div_le_one hnpos]
        have hr : ((N % n : ℕ) : ℝ) ≤ n := by
          exact_mod_cast (Nat.mod_lt N hn.1).le
        have hr0 : (0 : ℝ) ≤ ((N % n : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_of_nonneg hr0]
        calc |((moebius n : ℤ) : ℝ)| * ((N % n : ℕ) : ℝ) ≤ 1 * ((N % n : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hmu hr0
          _ ≤ n := by rw [one_mul]; exact hr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [hN]
  have h3 : |S * N| ≤ N := by
    rw [hsum]
    have := abs_add_le (1 : ℝ) (∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) * ((N % n : ℕ) : ℝ) / n)
    rw [abs_one] at this
    linarith
  rw [abs_mul, abs_of_pos hNpos] at h3
  exact le_of_mul_le_mul_right (by linarith) hNpos
