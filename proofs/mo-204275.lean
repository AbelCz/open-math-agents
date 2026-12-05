import OMAStatements.S_mo_204275
import Mathlib

open OMA.S_mo_204275 in
theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have hd : (1 + s ^ 2 + t ^ 2) ≠ 0 := by positivity
  have h1w : 1 + w s t = 2 / (1 + s ^ 2 + t ^ 2) := by
    unfold w; field_simp; ring
  have hne : 1 + w s t ≠ 0 := by rw [h1w]; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold u v w; field_simp; ring
  · rw [div_eq_iff hne, h1w]; unfold u; field_simp
  · rw [div_eq_iff hne, h1w]; unfold v; field_simp
