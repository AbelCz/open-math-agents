import OMAStatements.S_mo_298082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c e
  have : ∀ y : X, (c + c - 2 * c) / dist x y ^ e = 0 := fun y => by ring_nf
  simp [this]
