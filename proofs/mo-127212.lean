import OMAStatements.S_mo_127212

open OMA.S_mo_127212 MvPolynomial

lemma zxy_prime_mem (P : Ideal ZXY) [hP : P.IsPrime] (n : ℤ) (hn : n ≠ 0) (h : C n ∈ P) :
    ∃ p : ℕ, p.Prime ∧ (C (p : ℤ) : ZXY) ∈ P := by
  set Q : Ideal ℤ := P.comap (C : ℤ →+* ZXY) with hQ
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hg0'⟩ := (IsPrincipalIdealRing.principal Q)
  have hg : Q = Ideal.span {g} := hg0'
  have hnQ : n ∈ Q := h
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg] at hnQ
    simp at hnQ
    exact hn hnQ
  have hgp : Prime g := by
    rw [← Ideal.span_singleton_prime hg0, ← hg]
    exact hQp
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hgp, ?_⟩
  have : ((g.natAbs : ℕ) : ℤ) ∈ Q := by
    rw [hg]
    exact Ideal.mem_span_singleton.2 (Int.dvd_natAbs.2 dvd_rfl)
  exact this

lemma zxy_ker_le (P : Ideal ZXY) (p : ℕ) (h : (C (p : ℤ) : ZXY) ∈ P) :
    RingHom.ker (toFiber p) ≤ P := by
  unfold toFiber
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.span_le]
  simpa using h

lemma zxy_surj (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

lemma zxy_generic (P : Ideal ZXY) [hP : P.IsPrime] (h : ∀ n : ℤ, n ≠ 0 → (C n : ZXY) ∉ P) :
    ∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P := by
  let _ : Algebra ZXY (MvPolynomial (Fin 2) ℚ) := MvPolynomial.algebraMvPolynomial
  have hloc : IsLocalization ((nonZeroDivisors ℤ).map (C (σ := Fin 2))) (MvPolynomial (Fin 2) ℚ) :=
    inferInstance
  have hd : Disjoint (((nonZeroDivisors ℤ).map (C (σ := Fin 2)) : Submonoid ZXY) : Set ZXY)
      (P : Set ZXY) := by
    rw [Set.disjoint_left]
    rintro x ⟨n, hn, rfl⟩ hx
    exact h n (nonZeroDivisors.ne_zero hn) hx
  refine ⟨P.map (algebraMap ZXY (MvPolynomial (Fin 2) ℚ)),
    IsLocalization.isPrime_of_isPrime_disjoint ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
      (MvPolynomial (Fin 2) ℚ) P hP hd, ?_⟩
  exact IsLocalization.under_map_of_isPrime_disjoint ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
      (MvPolynomial (Fin 2) ℚ) hP hd

lemma int_isJacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases hbot : I = ⊥
  · subst hbot
    refine ⟨{J | J.IsMaximal}, fun J hJ => Or.inl hJ, ?_⟩
    refine le_antisymm bot_le ?_
    intro x hx
    rw [Submodule.mem_sInf] at hx
    by_contra hx0
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpm : (Ideal.span {(p : ℤ)}).IsMaximal := by
      haveI : Fact p.Prime := ⟨hp⟩
      exact (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
        (Nat.prime_iff_prime_int.1 hp) |>.isMaximal (by simpa using hp.ne_zero)
    have := hx _ hpm
    rw [Ideal.mem_span_singleton] at this
    have h2 := Int.natAbs_dvd_natAbs.2 this
    simp only [Int.natAbs_natCast] at h2
    have hx0' : x.natAbs ≠ 0 := by simpa using hx0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0') h2
    omega
  · exact ⟨{I}, by simpa using Or.inl (hI.isMaximal hbot), by simp⟩

lemma zxy_max_mem (P : Ideal ZXY) [hP : P.IsMaximal] : ∃ n : ℤ, n ≠ 0 ∧ (C n : ZXY) ∈ P := by
  haveI := int_isJacobson
  have hint := MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing (n := 2) (R := ℤ) P
  have hb : (⊥ : Ideal (ZXY ⧸ P)).IsMaximal := (Ideal.bot_quotient_isMaximal_iff _).mpr hP
  have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal'
    ((Ideal.Quotient.mk P).comp (C : ℤ →+* ZXY)) hint ⊥
  have heq : (⊥ : Ideal (ZXY ⧸ P)).comap ((Ideal.Quotient.mk P).comp (C : ℤ →+* ZXY)) =
      P.comap (C : ℤ →+* ZXY) := by
    rw [← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [heq] at hm
  have hne := Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨n, hn0, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  refine ⟨fun P => ⟨fun hP => ?_, ?_⟩, fun I _ P => ⟨?_, ?_⟩⟩
  · by_cases hc : ∃ n : ℤ, n ≠ 0 ∧ (C n : ZXY) ∈ P
    · obtain ⟨n, hn, h⟩ := hc
      obtain ⟨p, hp, hCp⟩ := zxy_prime_mem P n hn h
      right
      refine ⟨p, hp, P.map (toFiber p), ?_, ?_⟩
      · exact Ideal.map_isPrime_of_surjective (zxy_surj p) (zxy_ker_le P p hCp)
      · rw [Ideal.comap_map_of_surjective _ (zxy_surj p), ← RingHom.ker_eq_comap_bot]
        exact sup_eq_left.2 (zxy_ker_le P p hCp)
    · left
      exact zxy_generic P (fun n hn h => hc ⟨n, hn, h⟩)
  · rintro (⟨J, hJ, rfl⟩ | ⟨p, hp, J, hJ, rfl⟩)
    · exact Ideal.comap_isPrime _ _
    · exact Ideal.comap_isPrime _ _
  · rintro ⟨hIP, hPmax⟩
    obtain ⟨n, hn, h⟩ := zxy_max_mem P
    obtain ⟨p, hp, hCp⟩ := zxy_prime_mem P n hn h
    have hcomap : (P.map (toFiber p)).comap (toFiber p) = P := by
      rw [Ideal.comap_map_of_surjective _ (zxy_surj p), ← RingHom.ker_eq_comap_bot]
      exact sup_eq_left.2 (zxy_ker_le P p hCp)
    refine ⟨p, hp, P.map (toFiber p), ?_, Ideal.map_mono hIP, hcomap⟩
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ (zxy_surj p) hPmax).resolve_left ?_
    intro htop
    rw [htop, Ideal.comap_top] at hcomap
    exact hPmax.ne_top hcomap.symm
  · rintro ⟨p, hp, J, hJ, hIJ, rfl⟩
    exact ⟨Ideal.map_le_iff_le_comap.1 hIJ, Ideal.comap_isMaximal_of_surjective _ (zxy_surj p)⟩
