import OMAStatements.S_mo_290245
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have key := h 1 1 0 0 0 0 1 0 (by norm_num) (by norm_num) 0 (by simp [OMA.S_mo_290245.line])
  have hl : (OMA.S_mo_290245.line 1 1 0 0) = fun x => -x := by
    funext x
    simp [OMA.S_mo_290245.line]
  rw [hl] at key
  simp at key
