import OMAStatements.S_arxiv_1803_09558
import Mathlib

-- Credit: @AbelCz

lemma pow_order_lc {k : Type*} [Field k] (b : LaurentSeries k) (hb : b ≠ 0) (n : ℕ) :
    (b ^ n).order = (n : ℤ) * b.order ∧ (b ^ n).leadingCoeff = b.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlc : b.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hb
    have hne : (b ^ n).leadingCoeff * b.leadingCoeff ≠ 0 := by
      rw [ih.2]; exact mul_ne_zero (pow_ne_zero _ hlc) hlc
    rw [pow_succ]
    refine ⟨?_, ?_⟩
    · rw [HahnSeries.order_mul_of_ne_zero hne, ih.1]; push_cast; ring
    · rw [HahnSeries.leadingCoeff_mul, ih.2, pow_succ]

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have hnot : ∀ b : LaurentSeries k, b ^ p ≠ f := by
    intro b hbf
    have hb : b ≠ 0 := by
      rintro rfl
      exact hf (by rw [← hbf]; exact zero_pow hp.ne_zero)
    obtain ⟨ho, hl⟩ := pow_order_lc b hb p
    rw [hbf] at ho hl
    have hlc : f.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hf
    apply hlc
    rw [HahnSeries.leadingCoeff_eq]
    apply hsupport
    rw [ho]
    exact dvd_mul_right _ _
  haveI : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) :=
    ⟨X_pow_sub_C_irreducible_of_prime hp hnot⟩
  exact Field.toIsField _
