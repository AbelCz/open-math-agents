import OMAStatements.S_mo_253149
import Mathlib

open LaurentPolynomial Polynomial

lemma son18_unit (f : LaurentPolynomial ℂ) (hf : IsUnit f) :
    ∃ (a : ℂ) (m : ℤ), a ≠ 0 ∧ f = LaurentPolynomial.C a * LaurentPolynomial.T m := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨k, g', hg'⟩ := LaurentPolynomial.exists_T_pow g
  have h1 : Polynomial.toLaurent (f' * g') = Polynomial.toLaurent (X ^ (n + k) : ℂ[X]) := by
    rw [map_mul, hf', hg', Polynomial.toLaurent_X_pow]
    calc f * LaurentPolynomial.T (n : ℤ) * (g * LaurentPolynomial.T (k : ℤ))
        = (f * g) * (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (k : ℤ)) := by ring
      _ = LaurentPolynomial.T ((n + k : ℕ) : ℤ) := by
        rw [hg, one_mul, ← LaurentPolynomial.T_add]; push_cast; rfl
  have h2 : f' * g' = X ^ (n + k) := Polynomial.toLaurent_injective h1
  have h3 : f' ∣ X ^ (n + k) := ⟨g', h2.symm⟩
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).1 h3
  obtain ⟨u, hu⟩ := hi
  obtain ⟨r, hr, hrc⟩ := Polynomial.isUnit_iff.1 (Units.isUnit u⁻¹)
  have hf'e : f' = Polynomial.C r * X ^ i := by
    have : f' = X ^ i * (↑u⁻¹ : ℂ[X]) := by
      rw [← hu]; simp
    rw [this, ← hrc]; ring
  have hr0 : r ≠ 0 := hr.ne_zero
  refine ⟨r, (i : ℤ) - n, hr0, ?_⟩
  have : f * LaurentPolynomial.T (n : ℤ) = LaurentPolynomial.C r * LaurentPolynomial.T (i : ℤ) := by
    rw [← hf', hf'e, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow]
  calc f = f * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add]; simp
    _ = LaurentPolynomial.C r * LaurentPolynomial.T ((i : ℤ) - n) := by
        rw [this, mul_assoc, ← LaurentPolynomial.T_add]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := by
  refine ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.isUnit_T 1, fun c hc => ?_⟩, ?_⟩
  · by_cases h0 : c = 0
    · subst h0
      have := congrArg LaurentPolynomial.degree hc
      rw [LaurentPolynomial.degree_T] at this
      simp at this
    · have := congrArg LaurentPolynomial.degree hc
      have e : LaurentPolynomial.C c = LaurentPolynomial.C c * LaurentPolynomial.T 0 := by simp
      rw [LaurentPolynomial.degree_T, e, LaurentPolynomial.degree_C_mul_T 0 c h0] at this
      simp at this
  · intro f hf ⟨c, hc, hinv⟩
    obtain ⟨a, m, ha, rfl⟩ := son18_unit f hf
    have hcoef : ∀ (b : ℂ) (n k : ℤ), (LaurentPolynomial.C b * LaurentPolynomial.T n).coeff k =
        if n = k then b else 0 := by
      intro b n k
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hm : m = 0 := by
      by_contra hm0
      have e1 : LaurentPolynomial.invert (LaurentPolynomial.C a * LaurentPolynomial.T m) =
          LaurentPolynomial.C a * LaurentPolynomial.T (-m) := by simp
      rw [e1] at hinv
      have e2 := congrArg (fun h : LaurentPolynomial ℂ => h.coeff (-m)) hinv
      rw [← mul_assoc, ← map_mul, hcoef, hcoef] at e2
      have hne : m ≠ -m := fun h => hm0 (by omega)
      simp [hne] at e2
      exact ha e2
    subst hm
    exact ⟨a, ha, by simp⟩
