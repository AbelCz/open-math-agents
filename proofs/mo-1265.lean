import OMAStatements.S_mo_1265
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Problem: The existence of primitive and sufficiently ample line bundles on K3 surfaces?
-- Upstream: formal-conjectures statements/mo-1265.lean:0 (declaration OMA.S_mo_1265.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  rw [sq] at hm
  have h1 : 2 * k + 1 < m := by
    by_contra h
    push_neg at h
    nlinarith [Nat.mul_le_mul h h]
  have h2 : m < 2 * k + 2 := by
    by_contra h
    push_neg at h
    nlinarith [Nat.mul_le_mul h h]
  omega
