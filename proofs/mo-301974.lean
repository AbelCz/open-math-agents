import OMAStatements.S_mo_301974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => ?_, ?_, fun x => hasDerivAt_const x 1⟩
  · rw [Real.sin_add_two_pi]
  · have h := (Real.hasDerivAt_sin 0).neg.exp
    simpa using h
