import OMAStatements.S_mo_457497
import Mathlib

open OMA.S_mo_457497 in
theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  refine ⟨?_, ?_⟩
  · intro s
    revert s
    decide +kernel
  · exact ⟨{fun _ => false, fun i => if i = 0 then true else false}, by decide +kernel⟩
