import OMAStatements.S_mo_498644
import Mathlib

open Polynomial IntermediateField AdjoinRoot
open scoped IntermediateField LaurentPolynomial

namespace Son498644

universe u

theorem irr_gen : ∀ (n : ℕ), n ≠ 0 → ∀ {K : Type u} [Field K],
    (∀ m : ℕ, 0 < m → ∃ ζ : K, IsPrimitiveRoot ζ m) →
    ∀ {a : K}, (∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) →
    Irreducible (X ^ n - C a) := by
  intro n
  induction n using induction_on_primes with
  | zero => intro h; exact absurd rfl h
  | one => intro _ K _ _ a ha; simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    intro hn0 K _ hroots a ha
    have hn0' : n ≠ 0 := fun h => hn0 (by simp [h])
    rw [mul_comm]
    apply X_pow_mul_sub_C_irreducible
      (X_pow_sub_C_irreducible_of_prime hp (ha p hp (dvd_mul_right _ _)))
    intro E _ _ x hx
    have : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C hp.pos,
        WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
    have hrootsE : ∀ m : ℕ, 0 < m → ∃ ζ : K⟮x⟯, IsPrimitiveRoot ζ m := by
      intro m hm
      obtain ⟨ζ, hζ⟩ := hroots m hm
      exact ⟨algebraMap K _ ζ, hζ.map_of_injective (algebraMap K _).injective⟩
    apply IH hn0' hrootsE
    intro q hq hqn b hb
    obtain ⟨ζ, hζ⟩ := hroots (2 * q) (by have := hq.pos; omega)
    have hζq : ζ ^ q = -1 := by
      have := hζ.pow_eq_one
      have h2 : (ζ ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact this
      have h3 : ζ ^ q ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by have := hq.pos; omega) (by have := hq.pos; omega)
      have h4 : (ζ ^ q - 1) * (ζ ^ q + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd (sub_eq_zero.1 h) h3
      · exact eq_neg_of_add_eq_zero_left h
    apply ha q hq (dvd_mul_of_dvd_right hqn p) (ζ ^ (p + 1) * Algebra.norm _ b)
    rw [mul_pow, ← pow_mul, mul_comm (p + 1) q, pow_mul, hζq, ← map_pow, hb, ← adjoin.powerBasis_gen this,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    have hc : (minpoly K (adjoin.powerBasis this).gen).coeff 0 = -a := by
      simp [minpoly_gen, hx, hp.ne_zero.symm]
    have hd : (adjoin.powerBasis this).dim = p := by
      simp [adjoin.powerBasis_dim, hx, natDegree_X_pow_sub_C]
    rw [hc, hd]
    have h1 : ((-1 : K) ^ p) * ((-1) ^ p) = 1 := by rw [← mul_pow]; simp
    rw [pow_succ]
    linear_combination a * h1

theorem laurent_irr {K : Type} [Field K] (p : K[X]) (hp : Irreducible p) (hX : ¬ (X : K[X]) ∣ p) :
    Irreducible (toLaurent p) := by
  have hprime : Prime p := hp.prime
  have hI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hprime
  have hd : Disjoint (Submonoid.powers (X : K[X]) : Set K[X]) (Ideal.span {p} : Set K[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    have h1 : p ∣ X ^ k := Ideal.mem_span_singleton.1 hk
    have h2 : p ∣ X := hprime.dvd_of_dvd_pow h1
    obtain ⟨c, hc⟩ := h2
    rcases (irreducible_X (R := K)).isUnit_or_isUnit hc with h | h
    · exact hp.not_isUnit h
    · obtain ⟨u, hu⟩ := h
      exact hX ⟨↑u⁻¹, by rw [hc, ← hu]; simp⟩
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : K[X])) K[T;T⁻¹]
    (Ideal.span {p}) hI hd
  rw [Ideal.map_span, Set.image_singleton] at this
  have hne : toLaurent p ≠ 0 := by
    intro h
    exact hp.ne_zero (Polynomial.toLaurent_injective (by simpa using h))
  have h3 : Prime (algebraMap K[X] K[T;T⁻¹] p) := (Ideal.span_singleton_prime (by simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using hne)).1 this
  rw [LaurentPolynomial.algebraMap_eq_toLaurent] at h3
  exact h3.irreducible

end Son498644

theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hroots a ha n hn
  have ha0 : a ≠ 0 := by
    intro h
    exact ha 0 2 le_rfl (by rw [h]; norm_num)
  have hirr : Irreducible (Polynomial.X ^ n - Polynomial.C a⁻¹ : Polynomial K) :=
    Son498644.irr_gen n (by omega) hroots (fun p hp _ b hb => by
      apply ha b⁻¹ p hp.two_le
      rw [inv_pow, hb, inv_inv])
  have hX : ¬ (Polynomial.X : Polynomial K) ∣ (Polynomial.X ^ n - Polynomial.C a⁻¹) := by
    rw [Polynomial.X_dvd_iff]
    have hn' : (0 : ℕ) ≠ n := by omega
    simp [Polynomial.coeff_X_pow, hn', ha0]
  have h1 := Son498644.laurent_irr _ hirr hX
  have h2 : Polynomial.toLaurent (Polynomial.X ^ n - Polynomial.C a⁻¹ : Polynomial K) =
      LaurentPolynomial.T (n : ℤ) - LaurentPolynomial.C a⁻¹ := by
    simp
  rw [h2] at h1
  have hu : IsUnit (-(LaurentPolynomial.C a) : LaurentPolynomial K) := by
    refine (IsUnit.neg ?_)
    refine IsUnit.of_mul_eq_one (LaurentPolynomial.C a⁻¹) ?_
    rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h3 : (1 - LaurentPolynomial.C a * LaurentPolynomial.T (n : ℤ) : LaurentPolynomial K) =
      (-(LaurentPolynomial.C a)) * (LaurentPolynomial.T (n : ℤ) - LaurentPolynomial.C a⁻¹) := by
    have : LaurentPolynomial.C a * LaurentPolynomial.C a⁻¹ = (1 : LaurentPolynomial K) := by
      rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
    linear_combination (-1 : LaurentPolynomial K) * this
  rw [h3]
  exact (irreducible_isUnit_mul hu).2 h1
