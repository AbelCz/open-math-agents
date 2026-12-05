import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  by_contra hb
  have hk : 0 < 1 + k ^ 2 := by positivity
  have h3 : z.re * z.im * (1 + k ^ 2) = 0 := by nlinarith
  have h4 : z.re = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hb
    · linarith
  rw [h4] at h1
  nlinarith [sq_nonneg z.im, mul_self_nonneg z.im, mul_pos hk (lt_of_le_of_ne (sq_nonneg z.im) (Ne.symm (pow_ne_zero 2 hb)))]
