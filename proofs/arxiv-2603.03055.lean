import OMAStatements.S_arxiv_2603_03055
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2603_03055 in
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := by
  intro p _ hp5
  have hpp := Fact.out (p := p.Prime)
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨d, hd⟩ : ∃ d, d = (p - 1) / 2 := ⟨_, rfl⟩
  have hd1 : 2 * d + 1 = p := by omega
  have hL : legendreHW p = ∑ j ∈ Finset.range (d + 1), monomial j (((d.choose j : ℕ) : ZMod p)^2) := by
    rw [hd]; rfl
  have hdeg : (legendreHW p).natDegree ≤ d := by
    rw [hL]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (by simp at hj; omega)
  have hcoef : (legendreHW p).coeff d = 1 := by
    rw [hL]
    simp only [finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h
  have hm : (legendreHW p).Monic := monic_of_natDegree_le_of_coeff_eq_one d hdeg hcoef
  have hdn : (legendreHW p).natDegree = d := by
    apply le_antisymm hdeg
    exact le_natDegree_of_ne_zero (by rw [hcoef]; exact one_ne_zero)
  have hpar : (parameter p).Monic := by
    unfold parameter
    have : (X + X ^ 3 : Polynomial (ZMod p)) = X ^ 3 + X := add_comm _ _
    rw [this]
    exact monic_X_pow_add (by simp)
  have hpd : (parameter p).natDegree = 3 := by
    unfold parameter
    have : (X + X ^ 3 : Polynomial (ZMod p)) = X ^ 3 + X := add_comm _ _
    rw [this]
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hcm : ((legendreHW p).comp (parameter p)).coeff (d * 3) = 1 := by
    have h1 : ((legendreHW p).comp (parameter p)).natDegree = d * 3 := by
      rw [natDegree_comp, hdn, hpd]
    have h2 : ((legendreHW p).comp (parameter p)).leadingCoeff = 1 := by
      rw [leadingCoeff_comp (by omega), hm.leadingCoeff, hpar.leadingCoeff]; simp
    rw [← h1]; exact h2
  have htr : ∀ n, p ≤ n → (truncatedPeriod p).coeff n = 0 := by
    intro n hn
    unfold truncatedPeriod
    simp only [finsetSum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro j hj
    simp at hj
    rw [if_neg (by omega)]
  have h3 : p ≤ d * 3 := by omega
  constructor
  · intro h
    have := congrArg (fun q => q.coeff (d * 3)) h
    simp only [hcm, htr _ h3] at this
    exact one_ne_zero this
  · intro h
    have := congrArg (fun q => q.coeff (d * 3)) h
    simp only [hcm, coeff_neg, htr _ h3, neg_zero] at this
    exact one_ne_zero this
