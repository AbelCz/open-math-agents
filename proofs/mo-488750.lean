import OMAStatements.S_mo_488750
import Mathlib

open Finset

theorem OMA.pow_omega_le (m : ℕ) (hm : m ≠ 0) : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [Nat.card_divisors hm, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have : 0 < m.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
    (Nat.dvd_of_mem_primeFactors hp)
  omega

theorem OMA.div_sum (K : ℕ) : ∑ p ∈ range (K + 1), (p + 2).divisors.card
    ≤ ∑ d ∈ Icc 1 (K + 2), (K + 2) / d := by
  have h1 : ∀ p ∈ range (K + 1), (p + 2).divisors.card
      ≤ ∑ d ∈ Icc 1 (K + 2), if d ∣ p + 2 then 1 else 0 := by
    intro p hp
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro d hd
    have hp' := Finset.mem_range.1 hp
    have h1 := Nat.pos_of_mem_divisors hd
    have h2 := Nat.divisor_le hd
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h1, by omega⟩, Nat.dvd_of_mem_divisors hd⟩
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d hd
  rw [← Finset.card_filter, ← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card_of_injOn (fun p => p + 2)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  · intro a _ b _ h
    simpa using h

theorem OMA.div_sum_real (K : ℕ) : (∑ p ∈ range (K + 1), ((p + 2).divisors.card : ℝ))
    ≤ ((K + 2 : ℕ) : ℝ) * (1 + Real.log ((K + 2 : ℕ) : ℝ)) := by
  have h := OMA.div_sum K
  have h2 : ((∑ p ∈ range (K + 1), (p + 2).divisors.card : ℕ) : ℝ)
      ≤ ((∑ d ∈ Icc 1 (K + 2), (K + 2) / d : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sum] at h2
  refine h2.trans ?_
  rw [Nat.cast_sum]
  have h3 : ∀ d ∈ Icc 1 (K + 2), (((K + 2) / d : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * ((d : ℝ))⁻¹ := by
    intro d _
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h4 := harmonic_le_one_add_log (K + 2)
  rw [harmonic_eq_sum_Icc] at h4
  push_cast at h4 ⊢
  exact h4

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx N
  have hx0 : (0 : ℝ) ≤ x := by linarith
  set K := ⌊x⌋₊ with hK
  have hKx : (K : ℝ) ≤ x := Nat.floor_le hx0
  have hN : N = K + 2 := rfl
  have hterm : ∀ p ∈ (range (K + 1)).filter Nat.Prime,
      (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p
      ≤ ((p + 2).divisors.card : ℝ) * (Real.sqrt N * Real.log x) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
    have hpK : (p : ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.1 hp.1)
    have a1 : (2 : ℝ) ^ (p + 2).primeFactors.card ≤ ((p + 2).divisors.card : ℝ) := by
      exact_mod_cast OMA.pow_omega_le (p + 2) (by omega)
    have a2 : Real.sqrt (p + 2) ≤ Real.sqrt N := by
      apply Real.sqrt_le_sqrt
      rw [hN]; push_cast; linarith
    have a3 : Real.log p ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have a4 : 0 ≤ Real.log p := Real.log_nonneg hp1
    rw [mul_assoc]
    exact mul_le_mul a1 (mul_le_mul a2 a3 a4 (Real.sqrt_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) a4)
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsum : (∑ p ∈ (range (K + 1)).filter Nat.Prime, ((p + 2).divisors.card : ℝ))
      ≤ (N : ℝ) * (1 + Real.log N) := by
    refine le_trans ?_ (OMA.div_sum_real K)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  calc _ ≤ ((N : ℝ) * (1 + Real.log N)) * (Real.sqrt N * Real.log x) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg (Real.sqrt_nonneg _) hlogx)
    _ = _ := by ring
