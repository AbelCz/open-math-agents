import OMAReductions.R_oeis_a348058_R1

-- Step oeis-a348058.R1.H1: hypothesis H1 of reduction oeis-a348058.R1
-- Credit: @AbelCz
-- H1 := ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a348058.A235137 k + ∑ p ∈ k.primeFactors, k / p ≡ 0 [MOD k]

open Finset in
theorem son6_local (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (hp : p.Prime) (e : ℕ) (he : e = k.factorization p)
    (hpk : p ∣ k) :
    p ^ e ∣ OMA.S_oeis_a348058.A235137 k + ∑ q ∈ k.primeFactors, k / q := by
  have hk0 : k ≠ 0 := by omega
  have hpe : p ^ e ∣ k := he ▸ Nat.ordProj_dvd k p
  have he1 : 1 ≤ e := by
    rw [he]; exact (hp.dvd_iff_one_le_factorization hk0).1 hpk
  have hphi : e ≤ Nat.totient k := by
    have h1 : Nat.totient (p ^ e) ∣ Nat.totient k := Nat.totient_dvd_of_dvd hpe
    have h2 := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) h1
    rw [Nat.totient_prime_pow hp (by omega)] at h2
    have h3 : e - 1 < 2 ^ (e - 1) := Nat.lt_two_pow_self
    have h4 : 2 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp.two_le _
    have h5 : 1 ≤ p - 1 := by have := hp.two_le; omega
    calc e ≤ p ^ (e - 1) := by omega
      _ ≤ p ^ (e - 1) * (p - 1) := Nat.le_mul_of_pos_right _ h5
      _ ≤ _ := h2
  rw [← ZMod.natCast_eq_zero_iff]
  have hkz : ((k : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpe
  have hsum : ((OMA.S_oeis_a348058.A235137 k : ℕ) : ZMod (p ^ e)) =
      ((k - k / p : ℕ) : ZMod (p ^ e)) := by
    unfold OMA.S_oeis_a348058.A235137
    push_cast
    have key : ∀ j ∈ Finset.Icc 1 k, ((j : ZMod (p ^ e)) ^ Nat.totient k) = if p ∣ j then 0 else 1 := by
      intro j _
      split_ifs with h
      · obtain ⟨m, rfl⟩ := h
        have hd : p ^ e ∣ (p * m) ^ Nat.totient k :=
          dvd_trans (pow_dvd_pow p hphi) (pow_dvd_pow_of_dvd (dvd_mul_right p m) _)
        have := (ZMod.natCast_eq_zero_iff _ _).2 hd
        push_cast
        push_cast at this
        exact this
      · have hc : Nat.Coprime j (p ^ e) := by
          apply Nat.Coprime.pow_right
          exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
        obtain ⟨c, hc'⟩ := Nat.totient_dvd_of_dvd hpe
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hc)
        push_cast at h1
        rw [hc', pow_mul, h1, one_pow]
    have hcard : (Finset.filter (fun j => p ∣ j) (Finset.Icc 1 k)).card = k / p := by
      rw [← Nat.card_multiples' k p]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    have hcard2 : (Finset.filter (fun j => ¬ p ∣ j) (Finset.Icc 1 k)).card = k - k / p := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 k) (fun j => p ∣ j)
      simp only [Nat.card_Icc] at this
      omega
    rw [Finset.sum_congr rfl key, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one, hcard2]
  have hsum2 : ((∑ q ∈ k.primeFactors, k / q : ℕ) : ZMod (p ^ e)) = ((k / p : ℕ) : ZMod (p ^ e)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_eq_single_of_mem p (Nat.mem_primeFactors.2 ⟨hp, hpk, hk0⟩) ?_
    intro q hq hqp
    obtain ⟨hqprime, hqk, _⟩ := Nat.mem_primeFactors.1 hq
    have hcop : Nat.Coprime (p ^ e) q := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hp hqprime).2 (Ne.symm hqp)
    have hd : p ^ e ∣ k / q := by
      have : p ^ e ∣ q * (k / q) := by rw [Nat.mul_div_cancel' hqk]; exact hpe
      exact hcop.dvd_of_dvd_mul_left this
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_add, hsum, hsum2, ← Nat.cast_add, Nat.sub_add_cancel (Nat.div_le_self k p)]
  exact hkz

theorem OMA.solution : OMA.R_oeis_a348058_R1.H1 := by
  intro k hk
  show _ ≡ 0 [MOD k]
  have hk0 : k ≠ 0 := by omega
  rw [Nat.modEq_zero_iff_dvd]
  have hx : OMA.S_oeis_a348058.A235137 k + ∑ q ∈ k.primeFactors, k / q ≠ 0 := by
    have : 1 ≤ OMA.S_oeis_a348058.A235137 k := by
      unfold OMA.S_oeis_a348058.A235137
      calc 1 = 1 ^ Nat.totient k := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun j => j ^ Nat.totient k) (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.2 ⟨le_refl 1, hk⟩)
    omega
  rw [← Nat.factorization_prime_le_iff_dvd hk0 hx]
  intro p hp
  by_cases hpk : p ∣ k
  · have := son6_local k hk p hp _ rfl hpk
    exact (hp.pow_dvd_iff_le_factorization hx).1 this
  · rw [Nat.factorization_eq_zero_of_not_dvd hpk]; exact Nat.zero_le _
