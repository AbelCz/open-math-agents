import OMAStatements.S_mo_346180

open Set MvPolynomial OMA.S_mo_346180

theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I Q f hinf hprim g
    have hmem : ∀ h : R, h ∈ I ↔ ∀ J ∈ Q, h ∈ J := by
      intro h; rw [← hinf, Submodule.mem_finsetInf]; rfl
    constructor
    · rintro ⟨n, hn⟩ J hJ hf
      have h1 : f ^ n * g ∈ J := (hmem _).1 hn J hJ
      rcases (Ideal.isPrimary_iff.1 (hprim J hJ)).2 (x := g) (y := f ^ n) (by rwa [mul_comm]) with h | h
      · exact h
      · exact absurd (Ideal.mem_radical_of_pow_mem h) hf
    · intro H
      classical
      have hex : ∀ J ∈ Q, ∃ m : ℕ, f ^ m * g ∈ J := by
        intro J hJ
        by_cases hf : f ∈ J.radical
        · obtain ⟨m, hm⟩ := hf
          exact ⟨m, J.mul_mem_right _ hm⟩
        · exact ⟨0, by simpa using H J hJ hf⟩
      choose! m hm using hex
      refine ⟨Q.sup m, (hmem _).2 fun J hJ => ?_⟩
      have hle : m J ≤ Q.sup m := Finset.le_sup hJ
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have : f ^ (Q.sup m) * g = f ^ d * (f ^ m J * g) := by
        rw [hd, pow_add]; ring
      rw [this]
      exact J.mul_mem_left _ (hm J hJ)
  · intro k σ _ _ _ I f
    have hA : ∀ g : MvPolynomial σ k, (∃ n : ℕ, f ^ n * g ∈ I) →
        g ∈ vanishingIdeal k (zeroLocus k I \ {x | aeval x f = 0}) := by
      rintro g ⟨n, hn⟩ x ⟨hx1, hx2⟩
      have h1 := hx1 _ hn
      simp only [map_mul, map_pow] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 hx2
      · exact h
    have hB : ∀ g ∈ vanishingIdeal k (zeroLocus k I \ {x | aeval x f = 0}),
        ∃ m : ℕ, ∃ n : ℕ, f ^ n * g ^ m ∈ I := by
      intro g hg
      have : f * g ∈ vanishingIdeal k (zeroLocus k I) := by
        intro x hx
        show aeval x (f * g) = 0
        rw [map_mul]
        by_cases hfx : aeval x f = 0
        · rw [hfx, zero_mul]
        · rw [hg x ⟨hx, hfx⟩, mul_zero]
      rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)] at this
      obtain ⟨m, hm⟩ := this
      refine ⟨m, m, ?_⟩
      rw [← mul_pow]; exact hm
    ext x
    constructor
    · intro hx g hg
      exact hx g (hA g hg)
    · intro hx g hg
      obtain ⟨m, n, hmn⟩ := hB g hg
      have := hx (g ^ m) ⟨n, hmn⟩
      rw [map_pow] at this
      exact (pow_eq_zero_iff'.1 this).1
