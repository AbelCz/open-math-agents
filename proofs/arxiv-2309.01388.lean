import OMAStatements.S_arxiv_2309_01388
import Mathlib

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  classical
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨∑ i, ((r i).natAbs + 1), ?_⟩
  intro n hn
  have hni : ∀ i, (r i).natAbs + 1 ≤ n := fun i =>
    (Finset.single_le_sum (f := fun i => (r i).natAbs + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hn
  -- the polynomial lifts of the generators
  have hP : ∀ i, ∃ P : Polynomial k, Polynomial.toLaurent P = orbit n (g i) ∧
      Polynomial.aeval (0 : k) P = x₀ (g i) := by
    intro i
    by_cases hx : x (g i) = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [weights, hx]; simp
      · rw [limitValue, hx]; simp
    · have hl := hasLimit i hx
      by_cases hl0 : l i = 0
      · have h1 : x₀ (g i) = x (g i) := by rw [limitValue, if_pos hl0]
        have hr : r i = 0 := fixed i (by rw [h1]; exact hx)
        refine ⟨Polynomial.monomial 0 (x (g i)), ?_, ?_⟩
        · rw [Polynomial.toLaurent_C_mul_T, weights, hl0, hr]; simp
        · rw [h1, Polynomial.aeval_monomial]; simp
      · have hlpos : 1 ≤ l i := by omega
        have hni' := hni i
        have he : 1 ≤ (n : ℤ) * l i + r i := by
          have h1 : (n : ℤ) ≤ (n : ℤ) * l i := by nlinarith
          have h2 : ((r i).natAbs : ℤ) + 1 ≤ n := by exact_mod_cast hni'
          have h3 : -((r i).natAbs : ℤ) ≤ r i := by
            rw [Int.natCast_natAbs]; exact neg_abs_le _
          linarith
        obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = (n : ℤ) * l i + r i :=
          ⟨((n : ℤ) * l i + r i).toNat, Int.toNat_of_nonneg (by linarith)⟩
        have hd1 : d ≠ 0 := by
          intro h0; rw [h0] at hd; simp at hd; omega
        refine ⟨Polynomial.monomial d (x (g i)), ?_, ?_⟩
        · rw [Polynomial.toLaurent_C_mul_T, weights, hd]
        · rw [limitValue, if_neg hl0, Polynomial.aeval_monomial]
          simp [hd1]
  choose P hP1 hP2 using hP
  have hinj : Function.Injective (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] LaurentPolynomial k) :=
    Polynomial.toLaurent_injective
  set R := (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] LaurentPolynomial k).range with hR
  have hmem : ∀ a, orbit n a ∈ R := by
    have hle : (⊤ : Subalgebra k A) ≤ R.comap (orbit n) := by
      rw [← generates]
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact ⟨P i, hP1 i⟩
    intro a
    exact hle (Algebra.mem_top : a ∈ (⊤ : Subalgebra k A))
  let e := AlgEquiv.ofInjective (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] LaurentPolynomial k) hinj
  let ext' : A →ₐ[k] Polynomial k := (e.symm : R →ₐ[k] Polynomial k).comp ((orbit n).codRestrict R hmem)
  have hext : ∀ a, Polynomial.toLaurent (ext' a) = orbit n a := by
    intro a
    have h1 : e (ext' a) = (orbit n).codRestrict R hmem a := e.apply_symm_apply _
    have h2 := congrArg Subtype.val h1
    exact h2
  refine ⟨ext', ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    show Polynomial.toLaurentAlg (ext' a) = orbit n a
    exact hext a
  · apply AlgHom.ext_of_adjoin_eq_top generates
    rintro _ ⟨i, rfl⟩
    show Polynomial.aeval (0 : k) (ext' (g i)) = x₀ (g i)
    have : ext' (g i) = P i := Polynomial.toLaurent_injective ((hext (g i)).trans (hP1 i).symm)
    rw [this, hP2]
