import OMAStatements.S_arxiv_2011_03268

-- Problem: Periodic de Rham bundles over curves
-- Upstream: formal-conjectures statements/arxiv-2011.03268.lean:0 (declaration OMA.S_arxiv_2011_03268.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_split (x a : ℕ) : ∀ m : ℕ, ∑ i ∈ Finset.range (a * m), x ^ i
    = (∑ i ∈ Finset.range a, x ^ i) * ∑ i ∈ Finset.range m, (x ^ a) ^ i := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, ← pow_mul, mul_comm]

lemma OMA.fab_geo (l : ℕ) (hl0 : 0 < l) : ∀ (j x n : ℕ), x ≡ 1 [MOD l] → l ^ j ∣ n →
    l ^ j ∣ ∑ i ∈ Finset.range n, x ^ i := by
  intro j
  induction j with
  | zero => intro x n _ _; simp
  | succ j ih =>
    intro x n hx hn
    have hl : l ∣ n := Dvd.dvd.trans (Dvd.intro_left (l ^ j) (by rw [pow_succ])) hn
    obtain ⟨m, rfl⟩ := hl
    rw [OMA.fab_split, pow_succ, mul_comm (l ^ j) l]
    apply Nat.mul_dvd_mul
    · have h1 : ∑ i ∈ Finset.range l, x ^ i ≡ ∑ i ∈ Finset.range l, 1 [MOD l] := by
        apply Nat.ModEq.sum
        intro i _
        simpa using hx.pow i
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
      exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (by simp [Nat.ModEq]))
    · apply ih
      · simpa using hx.pow l
      · rw [pow_succ, mul_comm (l ^ j) l] at hn
        exact (Nat.mul_dvd_mul_iff_left hl0).1 hn

lemma OMA.fab_id (c : ℕ) : ∀ n : ℕ, c * (∑ i ∈ Finset.range n, (c + 1) ^ i) + 1 = (c + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, ← ih]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hpN hq1 hqN hqp d N' q' hd hN hq k _
  have hN0 : N ≠ 0 := by omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  have hdN : d ∣ N := hd ▸ Nat.gcd_dvd_left _ _
  have hNM : N ∣ N * d ^ (k + 1) := Dvd.intro _ rfl
  have hphi : Nat.totient N ∣ Nat.totient (N * d ^ (k + 1)) := Nat.totient_dvd_of_dvd hNM
  have hid := OMA.fab_id c (Nat.totient (N * d ^ (k + 1)))
  have hpow : (c + 1) ^ Nat.totient (N * d ^ (k + 1)) ≡ 1 [MOD N] := by
    obtain ⟨t, ht⟩ := hphi
    rw [ht, pow_mul]
    simpa using (Nat.ModEq.pow_totient hpN).pow t
  have hdiv : N ∣ c * ∑ i ∈ Finset.range (Nat.totient (N * d ^ (k + 1))), (c + 1) ^ i := by
    have h1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.succ_pos c))).1 hpow.symm
    rw [← hid] at h1
    simpa using h1
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l j hl hlj
  by_cases hlc : l ∣ c
  · apply OMA.fab_geo l hl.pos
    · exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hlc)).symm
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp
      have hlN : l ∣ N := Dvd.dvd.trans (dvd_pow_self l (by omega)) hlj
      have hlq : l ∣ q - 1 := by
        have h1 : q ≡ c + 1 [MOD l] := hqp.of_dvd hlN
        have h2 : c + 1 ≡ 1 [MOD l] := ((Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hlc)).symm
        exact (Nat.modEq_iff_dvd' hq1).1 (h1.trans h2).symm
      have hld : l ∣ d := hd ▸ Nat.dvd_gcd hlN hlq
      have h3 : l ^ (j + 1) ∣ N * d ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_dvd_mul hlj (Dvd.dvd.trans hld (dvd_pow_self d (by omega)))
      have h4 := Nat.totient_dvd_of_dvd h3
      rw [Nat.totient_prime_pow_succ hl] at h4
      exact Dvd.dvd.trans (Dvd.intro _ rfl) h4
  · have hcop : Nat.Coprime (l ^ j) c := Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hl).2 hlc)
    exact hcop.dvd_of_dvd_mul_left (Dvd.dvd.trans hlj hdiv)
