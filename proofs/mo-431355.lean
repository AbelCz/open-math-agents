import OMAStatements.S_mo_431355
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  set P : Polynomial ℂ := ∏ x ∈ nodes, (X - C (x : ℂ)) with hP
  have hroot : ∀ x ∈ nodes, P.eval (x : ℂ) = 0 := by
    intro x hx
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have hne : P.eval (Complex.I * (ω : ℂ)) ≠ 0 := by
    rw [hP, eval_prod, Finset.prod_ne_zero_iff]
    intro x _ h0
    simp only [eval_sub, eval_X, eval_C] at h0
    have h1 := congrArg Complex.im h0
    simp at h1
    exact hω h1
  refine ⟨fun z => f z + (target - f (Complex.I * ω)) / P.eval (Complex.I * ω) * P.eval z,
    ?_, ?_, ?_⟩
  · exact hf.add (P.differentiable.const_mul _)
  · intro x hx
    simp only [hroot x hx, mul_zero, add_zero]
  · simp only
    rw [div_mul_cancel₀ _ hne]
    ring
