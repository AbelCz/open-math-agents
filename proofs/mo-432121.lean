import OMAStatements.S_mo_432121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rcases Int.isUnit_iff.mp hd with h | h
  · exact h
  · omega
