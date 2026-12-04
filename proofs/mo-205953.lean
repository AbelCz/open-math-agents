import OMAStatements.S_mo_205953
import Mathlib

open OMA.S_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  constructor
  · unfold values
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    have h' : a ^ 3 = b ^ 3 := by
      have h2 : 2 * a ^ 3 + 1 = 2 * b ^ 3 + 1 := h
      omega
    exact Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) h'
  · intro n
    have key : n ^ 3 ≤ t ^ 3 ↔ n ≤ t := Nat.pow_le_pow_iff_left (by norm_num)
    constructor
    · intro h
      exact key.mp (by omega)
    · intro h
      have := key.mpr h
      omega
