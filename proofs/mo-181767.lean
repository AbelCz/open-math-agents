import OMAStatements.S_mo_181767
import Mathlib

open OMA.S_mo_181767

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    revert v
    decide
  · intro v w h
    revert v w
    decide
  · intro v w hne h
    revert v w
    decide
