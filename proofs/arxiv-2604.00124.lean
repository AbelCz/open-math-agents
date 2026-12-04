import OMAStatements.S_arxiv_2604_00124
import Mathlib

-- Credit: @AbelCz

open OMA.S_arxiv_2604_00124 in
lemma translate_sum_deg {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] {k : ℕ} (p : ι → Fin k) :
    (translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree ≤ 1 := by
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
  simp only [OMA.S_arxiv_2604_00124.translate, MvPolynomial.eval₂Hom_X']
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · exact (MvPolynomial.totalDegree_X _).le

open OMA.S_arxiv_2604_00124 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  refine ⟨?_, ?_⟩
  · intro L R _ _ K _ P weight f g z
    simp only [multiplyBySum, shuffle]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : ∑ i : L ⊕ R, z i = ∑ i : L, z (σ (Sum.inl i)) + ∑ j : R, z (σ (Sum.inr j)) := by
      rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    rw [this]; ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hp hne
    have hmul : translate p (f * ∑ i, MvPolynomial.X i) =
        translate p f * translate p (∑ i, MvPolynomial.X i) := map_mul _ _ _
    rw [hmul] at hne ⊢
    have hf0 : translate p f ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have h1 := hf k p hk hp hf0
    have h2 := translate_sum_deg (R := R) p
    have h3 : (translate p f * translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree
        ≤ (translate p f).totalDegree + 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have h4 : ((translate p f * translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree : ℤ)
        ≤ ((translate p f).totalDegree : ℤ) + 1 := by exact_mod_cast h3
    linarith
