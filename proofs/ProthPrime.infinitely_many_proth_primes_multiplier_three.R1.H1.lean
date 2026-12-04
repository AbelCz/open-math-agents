import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1

-- Step ProthPrime.infinitely_many_proth_primes_multiplier_three.R1.H1
-- Credit: @AbelCz

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R1.H1 := by
  intro n
  generalize hN : 3 * 2 ^ (n + 1) + 1 = N
  intro a hn ha
  have hx : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN1 : N ≠ 1 := by omega
  by_contra hnp
  have hNpos : 0 < N := by omega
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self hNpos hnp
  set q := N.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime hN1
  have : Fact q.Prime := ⟨hqp⟩
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqN
    omega
  let f : ZMod N →+* ZMod q := ZMod.castHom hqN (ZMod q)
  have hb : (f a ^ 3) ^ (2 ^ n) = -1 := by
    rw [← pow_mul, show 3 * 2 ^ n = 3 * 2 ^ n from rfl, ← map_pow, ha, map_neg, map_one]
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = 1 + (-1) * (-1) * 1 := by ring
          _ = 1 + (-1) * 1 * 1 := by rw [h]
          _ = 0 := by ring
      push_cast; rw [← one_add_one_eq_two]; exact this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 this
    exact hq2 this
  have hord : orderOf (f a ^ 3) = 2 ^ (n + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hb]; exact hne
    · rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul, hb]; ring
  have hne0 : f a ^ 3 ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hb
    have : (0 : ZMod q) = -1 := hb
    have h1 : (1 : ZMod q) = 0 := by
      have := congrArg (fun x => -x) this
      simpa using this.symm
    exact one_ne_zero h1
  have hdvd : 2 ^ (n + 1) ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hne0
  have hq1 : 2 ^ (n + 1) + 1 ≤ q := by
    have hq0 : 0 < q - 1 := by have := hqp.two_le; omega
    have := Nat.le_of_dvd hq0 hdvd
    omega
  nlinarith
