import OMAStatements.S_mo_252352
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hp : (X ^ 2 - C 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_neg, map_one]; ring
  have hdeg : (X ^ 2 - C 1 : ℝ[X]).natDegree = 2 * 1 := by
    rw [natDegree_X_pow_sub_C]
  have hcomp : (X ^ 2 - C 1 : ℝ[X]).comp (-X) = X ^ 2 - C 1 := by
    simp only [sub_comp, pow_comp, X_comp, C_comp]; ring
  have hroots : (X ^ 2 - C 1 : ℝ[X]).roots.card = (X ^ 2 - C 1 : ℝ[X]).natDegree := by
    rw [hdeg, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  obtain ⟨q, -, -, hq⟩ := h 1 (X ^ 2 - C 1) one_pos hdeg hcomp hroots
  have h0 := congrArg (Polynomial.eval 0) hq
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_comp, eval_neg, neg_zero] at h0
  nlinarith [mul_self_nonneg (eval 0 q)]
