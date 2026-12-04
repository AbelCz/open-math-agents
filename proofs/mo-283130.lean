import OMAStatements.S_mo_283130
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨?_, ?_⟩
  · intro K V W _ _ _ _ _ f n
    exact ⟨fun v v' => TensorProduct.map_tmul f f v v',
      fun vs => exteriorPower.map_apply_ιMulti f vs⟩
  · intro K V W _ _ _ _ _ m n b c
    refine ⟨fun A => ?_, fun f => ?_⟩
    · refine ⟨(LinearMap.toMatrix b c).symm A, by simp, ?_⟩
      intro g hg
      rw [← hg]
      simp
    · exact LinearMap.toMatrix_transpose f
