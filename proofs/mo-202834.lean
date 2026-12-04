import OMAStatements.S_mo_202834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  have h1 : (w - z) * σ (w - z) = (z - w) * σ (z - w) := by
    simp only [map_sub]; ring
  rw [h1, mul_comm (w - σ w)]
