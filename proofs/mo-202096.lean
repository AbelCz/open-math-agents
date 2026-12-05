import OMAStatements.S_mo_202096
import Mathlib

open OMA.S_mo_202096 in
theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [matrix]⟩
    rw [Matrix.det_fin_three]
    revert s
    decide +kernel
  · intro s i j hij
    simp only [matrix, if_neg hij]
    split_ifs <;> norm_num
  · decide +kernel
  · decide +kernel
