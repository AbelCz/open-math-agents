import OMAStatements.S_mo_194343

-- Problem: Prime factors of $\sum_{i\in I} \zeta_p^i$
-- Upstream: formal-conjectures statements/mo-194343.lean:0 (declaration OMA.S_mo_194343.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open scoped NumberField
open OMA.S_mo_194343

lemma son44_A {K : Type} [Field K] [NumberField K] (l : ℕ) (hl : l.Prime) (x : 𝓞 K) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ x ∈ P) ↔
      l ∣ (Algebra.norm ℤ x).natAbs := by
  constructor
  · rintro ⟨P, hP, hu, hx⟩
    have h1 : Ideal.absNorm (P.under ℤ) ∣ Ideal.absNorm P := Int.absNorm_under_dvd_absNorm P
    have h2 : Ideal.absNorm P ∣ (Algebra.norm ℤ x).natAbs := by
      rw [← Ideal.absNorm_span_singleton]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have h3 : Ideal.absNorm (P.under ℤ) = l := by
      rw [hu, Ideal.absNorm_span_singleton]
      simp
    rw [h3] at h1
    exact h1.trans h2
  · intro h
    rw [← Ideal.absNorm_span_singleton] at h
    obtain ⟨P, hM, hu, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ h
    refine ⟨P, hM.isPrime, hu, ?_⟩
    have := Ideal.dvd_iff_le.mp hd
    exact this (Ideal.mem_span_singleton_self x)

lemma son44_B (p : ℕ) (hp : p.Prime) {K : Type} [Field K] [NumberField K] (z : 𝓞 K)
    (hz : IsPrimitiveRoot z p) : ¬ Occurs (p := p) z p := by
  rintro ⟨I, hI, P, hP, hu, hmem⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpP : ((p : ℤ) : 𝓞 K) ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := by rw [hu]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under_def] using this
  have : P.IsPrime := hP
  have : IsDomain (𝓞 K ⧸ P) := Ideal.Quotient.isDomain P
  have hch : CharP (𝓞 K ⧸ P) p := by
    have : Nontrivial (𝓞 K ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    rw [CharP.charP_iff_prime_eq_zero hp]
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hpP
    simpa using this
  have hz1 : Ideal.Quotient.mk P z = 1 := by
    have h0 : (Ideal.Quotient.mk P z - 1) ^ p = 0 := by
      rw [sub_pow_char, ← map_pow, hz.pow_eq_one]; simp
    have := pow_eq_zero_iff (n := p) hp.ne_zero |>.mp h0
    exact sub_eq_zero.mp this
  have hs : Ideal.Quotient.mk P (rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
    simp [rootSum, map_sum, map_pow, hz1]
  have hz0 : Ideal.Quotient.mk P (rootSum z I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [hs] at hz0
  have hd : p ∣ I.card := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p _).mp hz0
  have hpos : 0 < I.card := by
    rcases Nat.eq_zero_or_pos I.card with h | h
    · rw [Finset.card_eq_zero] at h; subst h; simp [rootSum] at hI
    · exact h
  have hle : I.card ≤ p - 1 := by
    simpa using Finset.card_le_univ I
  have := Nat.le_of_dvd hpos hd
  have := hp.two_le
  omega

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp _ K _ _ _ z hz
  refine ⟨?_, son44_B p hp z hz⟩
  intro l hl
  classical
  unfold normProduct
  rw [Prime.dvd_finsetProd_iff hl.prime]
  constructor
  · rintro ⟨I, hI, hex⟩
    exact ⟨I, by simpa using hI, (son44_A l hl _).mp hex⟩
  · rintro ⟨I, hI, hd⟩
    exact ⟨I, by simpa using hI, (son44_A l hl _).mpr hd⟩
