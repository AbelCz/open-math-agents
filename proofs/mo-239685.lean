import OMAStatements.S_mo_239685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hnz hβ x y z
  have key : ∀ x y z, h * (h * β (β x y) z) = (x * y - y * x) * z - z * (x * y - y * x) := by
    intro x y z
    rw [hβ, mul_sub, ← mul_assoc, hβ, ← mul_assoc, hc z, mul_assoc, hβ]
  apply hnz
  apply hnz
  rw [mul_add, mul_add, mul_add, mul_add, key, key, key]
  noncomm_ring
