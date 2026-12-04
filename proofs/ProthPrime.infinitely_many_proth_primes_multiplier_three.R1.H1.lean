import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1

-- Step ProthPrime.infinitely_many_proth_primes_multiplier_three.R1.H1: hypothesis H1 of reduction ProthPrime.infinitely_many_proth_primes_multiplier_three.R1
-- Credit: @AbelCz
-- H1 := ∀ (n : ℕ) (a : ZMod (3 * 2 ^ (n + 1) + 1)),     1 ≤ n → a ^ (3 * 2 ^ n) = -1 → (3 * 2 ^ (n + 1) + 1).Prime

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro n a hn ha
  by_contra hnp
  have hpos : 0 < 2 ^ (n + 1) := by positivity
  have hN1 : 3 * 2 ^ (n + 1) + 1 ≠ 1 := by omega
  have hq : (3 * 2 ^ (n + 1) + 1).minFac.Prime := Nat.minFac_prime hN1
  have hsq : (3 * 2 ^ (n + 1) + 1).minFac ^ 2 ≤ 3 * 2 ^ (n + 1) + 1 :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : (3 * 2 ^ (n + 1) + 1).minFac ∣ 3 * 2 ^ (n + 1) + 1 := Nat.minFac_dvd _
  generalize (3 * 2 ^ (n + 1) + 1).minFac = q at hq hsq hdvd
  haveI : Fact q.Prime := ⟨hq⟩
  let b : ZMod q := ZMod.castHom hdvd (ZMod q) a
  have hb : b ^ (3 * 2 ^ n) = -1 := by
    have := map_pow (ZMod.castHom hdvd (ZMod q)) a (3 * 2 ^ n)
    rw [ha, map_neg, map_one] at this
    exact this.symm
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hdvd
    omega
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  set c : ZMod q := b ^ 3 with hc
  have hc1 : c ^ (2 ^ n) = -1 := by
    rw [hc, ← pow_mul]; exact hb
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc2 : c ^ (2 ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul, hc1]; norm_num
  have hc3 : ¬ c ^ (2 ^ n) = 1 := by rw [hc1]; exact hne
  have hord : orderOf c = 2 ^ (n + 1) := orderOf_eq_prime_pow hc3 hc2
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hc1
    have : (1 : ZMod q) = 0 := by linear_combination hc1
    exact one_ne_zero this
  have hd : orderOf c ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hc0
  have hle : 2 ^ (n + 1) ≤ q - 1 := by
    rw [← hord]; exact Nat.le_of_dvd (by have := hq.two_le; omega) hd
  have h4 : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (n + 1) + 1 ≤ q := by have := hq.two_le; omega
  nlinarith
