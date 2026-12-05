import OMAStatements.S_mo_330312
import Mathlib

open OMA.S_mo_330312 in
theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hu h j
  have := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
  rw [← this]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(hu i j).1, (hu i j).2]
