import OMAStatements.S_mo_484571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  have h422 : ∀ n ∈ Finset.Icc 1 24, n ^ 422 % 4900 = n ^ 2 % 4900 := by decide +kernel
  have hfin : ∀ r < 210, Nat.Coprime r 210 →
      (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by decide +kernel
  have hstep : ∀ n ∈ Finset.Icc 1 24, ∀ e, 2 ≤ e → n ^ (e + 420) ≡ n ^ e [MOD 4900] := by
    intro n hn e he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
    have e1 : n ^ (2 + d + 420) = n ^ d * n ^ 422 := by rw [← pow_add]; congr 1; omega
    have e2 : n ^ (2 + d) = n ^ d * n ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]
    exact Nat.ModEq.mul_left _ (h422 n hn)
  have hper : ∀ n ∈ Finset.Icc 1 24, ∀ e, 2 ≤ e → ∀ q, n ^ (e + 420 * q) ≡ n ^ e [MOD 4900] := by
    intro n hn e he q
    induction q with
    | zero => exact Nat.ModEq.refl _
    | succ q ih =>
      have e1 : e + 420 * (q + 1) = (e + 420 * q) + 420 := by ring
      rw [e1]
      exact (hstep n hn _ (by omega)).trans ih
  constructor
  · decide +kernel
  · intro p hp h3
    by_cases h5 : p = 5
    · subst h5; decide +kernel
    by_cases h7 : p = 7
    · subst h7; decide +kernel
    have hnd : ¬ p ∣ 210 := by
      intro hd
      have e : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
      rw [e] at hd
      rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h; omega
      rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h; omega
      rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).1 h; omega
    have hcop : Nat.Coprime (p % 210) 210 := by
      have h1 : Nat.Coprime p 210 := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      exact h1
    have hr0 : 1 ≤ p % 210 := by
      rcases Nat.eq_zero_or_pos (p % 210) with h | h
      · rw [h] at hcop; simp at hcop
      · exact h
    have hlt : p % 210 < 210 := Nat.mod_lt _ (by norm_num)
    have hfr := hfin (p % 210) hlt hcop
    have hpe : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by omega
    rw [Nat.dvd_iff_mod_eq_zero, show (70 : ℕ) ^ 2 = 4900 by norm_num, hpe, Finset.sum_nat_mod]
    rw [Finset.sum_nat_mod] at hfr
    have hc : ∑ n ∈ Finset.Icc 1 24, n ^ (2 * (p % 210) + 420 * (p / 210)) % 4900
        = ∑ n ∈ Finset.Icc 1 24, n ^ (2 * (p % 210)) % 4900 :=
      Finset.sum_congr rfl fun n hn => hper n hn _ (by omega) _
    rw [hc]
    exact hfr
