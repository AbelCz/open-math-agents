import OMAStatements.S_mo_332826
import Mathlib

open scoped Gradient

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  have hg : (∇ (fun _ : EuclideanSpace ℝ (Fin 3) => f 0 + 1)) = fun _ => 0 := by
    funext x
    simp [gradient]
  refine ⟨fun _ => f 0 + 1, ?_, fun x => ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · rw [hg]
    refine ⟨inner_zero_right _, ?_⟩
    simp [VectorField.lieBracket]
