import OMAStatements.S_mo_334778
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ A P
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [Matrix.trace]
  · have hmon := Matrix.charpoly_monic A
    have hdegc : A.charpoly.natDegree = N := by
      rw [Matrix.charpoly_natDegree_eq_dim]; simp
    have hne : A.charpoly ≠ 1 := by
      intro h
      rw [h] at hdegc
      simp at hdegc
      omega
    have hlt : P.natDegree < N := by
      have := natDegree_modByMonic_lt ((X : Polynomial ℂ) ^ k) hmon hne
      simpa [hdegc] using this
    have hAk : A ^ k = ∑ j ∈ Finset.range N, P.coeff j • A ^ j := by
      have h1 : (X : Polynomial ℂ) ^ k = P + A.charpoly * ((X : Polynomial ℂ) ^ k /ₘ A.charpoly) := by
        exact (modByMonic_add_div ((X : Polynomial ℂ) ^ k) A.charpoly).symm
      have h2 : aeval A ((X : Polynomial ℂ) ^ k) = aeval A P := by
        conv_lhs => rw [h1]
        simp [Matrix.aeval_self_charpoly]
      rw [← aeval_eq_sum_range' hlt, ← h2]
      simp
    rw [hAk, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Matrix.trace_smul]
