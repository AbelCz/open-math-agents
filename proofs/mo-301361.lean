import OMAStatements.S_mo_301361
import Mathlib

open OMA.S_mo_301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  refine ⟨?_, by decide⟩
  rw [Matrix.det_unique]
  simp [Matrix.mul_apply, Matrix.transpose_apply, boundary, Fin.sum_univ_three]
