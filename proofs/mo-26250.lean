import OMAStatements.S_mo_26250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  refine ⟨by rw [h, inv_inv, sq], ?_⟩
  have h1 : φ (t * a * t⁻¹) = φ a := by
    rw [map_mul, map_mul, map_inv, mul_comm (φ t) (φ a), mul_assoc, mul_inv_cancel, mul_one]
  rw [h, map_inv] at h1
  rw [sq, map_mul]
  calc φ a * φ a = (φ a)⁻¹ * φ a := by rw [h1]
    _ = 1 := inv_mul_cancel _
