import OMAStatements.S_mo_338752
import Mathlib

open OMA.S_mo_338752 in
theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have := h 0
      linear_combination this
    · intro h z
      linear_combination h
  · intro hne h
    have h1 : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    refine ⟨t / (1 - a), ?_, ?_⟩
    · field_simp; ring
    · field_simp; linear_combination (-1) * h
  · intro z w
    constructor
    · rw [dist_eq_norm, dist_eq_norm]
      have : a * z + t - (a * w + t) = a * (z - w) := by ring
      rw [this, norm_mul, ha, one_mul]
    · rw [dist_eq_norm, dist_eq_norm]
      have : b * z + u - (b * w + u) = b * (z - w) := by ring
      rw [this, norm_mul, hb, one_mul]
