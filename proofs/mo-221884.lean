import OMAStatements.S_mo_221884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  have hp : 0 < x ^ 2 + y ^ 2 := by
    rcases h with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  nlinarith
