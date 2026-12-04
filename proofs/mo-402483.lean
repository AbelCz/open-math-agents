import OMAStatements.S_mo_402483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hpos hf hg
  have hne : f x ≠ 0 := ne_of_gt hpos
  refine ⟨?_, ?_, ?_⟩
  · exact hf.inv hne
  · have h2 := (hg.neg).div (hf.pow 2) (pow_ne_zero 2 hne)
    refine h2.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
    field_simp
    ring
  · rw [le_div_iff₀ (pow_pos hpos 3), zero_mul, sub_nonneg]
