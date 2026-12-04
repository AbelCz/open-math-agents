import OMAStatements.S_arxiv_2202_13259
import Mathlib

open scoped Matrix Kronecker

open OMA.S_arxiv_2202_13259 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k ⟨U, hU1, hU2⟩ ⟨U', hU'1, hU'2⟩
  refine ⟨fun i => U i ⊗ₖ U' i, ?_, ?_⟩
  · intro i
    have h1 := (Matrix.mem_unitaryGroup_iff').mp (hU1 i)
    have h2 := (Matrix.mem_unitaryGroup_iff').mp (hU'1 i)
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose] at h1 h2 ⊢
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1, h2,
      Matrix.one_kronecker_one]
  · intro i j hij a b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    show ‖((U i ⊗ₖ U' i)ᴴ * (U j ⊗ₖ U' j)) (a1, a2) (b1, b2)‖ = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply,
      norm_mul, hU2 i j hij, hU'2 i j hij, Fintype.card_prod, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [one_div, one_div, one_div, mul_inv]
