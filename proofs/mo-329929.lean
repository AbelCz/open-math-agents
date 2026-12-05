import OMAStatements.S_mo_329929
import Mathlib

open OMA.S_mo_329929 in
theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M + 1) * x, by simp, fun x y => ⟨?_, ?_, by ring⟩, ?_⟩
  · simpa using (hasDerivAt_id x).const_mul (M + 1)
  · exact hasDerivAt_const y _
  · have : |M + 1| = M + 1 := abs_of_pos (by linarith)
    rw [this]
    simp
