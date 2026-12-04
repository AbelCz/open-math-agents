import OMAStatements.S_mo_344209
import Mathlib

-- Problem: Can one always modify normal crossing divisors to strict normal crossing by finite cover?
-- Upstream: formal-conjectures statements/mo-344209.lean:0 (declaration OMA.S_mo_344209.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    have e : (u^2-1)^3+(u^2-1)^2 = ((u^2-1)*u)^2 := by ring
    rw [e]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro u
    constructor
    · intro h
      have h2 : (2:ℂ) * ((u^2-1)*u) = 0 := by linear_combination h
      have h3 : (u^2-1)*u = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rcases mul_eq_zero.mp h3 with h4 | h4
      · have h5 : (u - 1) * (u + 1) = 0 := by linear_combination h4
        rcases mul_eq_zero.mp h5 with h6 | h6
        · right; left; linear_combination h6
        · right; right; linear_combination h6
      · left; exact h4
    · rintro (rfl | rfl | rfl) <;> norm_num
  · rintro u (rfl | rfl | rfl) <;> norm_num
