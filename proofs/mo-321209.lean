import OMAStatements.S_mo_321209
import Mathlib

open scoped TensorProduct

namespace Son18Ab

abbrev V := Fin 2 → ℂ

instance : LieRing V where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

instance : LieAlgebra ℂ V where
  lie_smul _ _ _ := by
    show (0 : V) = _ • 0
    simp

theorem br (x y : V) : ⁅x, y⁆ = 0 := rfl

instance : LieModule.IsTrivial V V := ⟨fun x m => br x m⟩

end Son18Ab

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  refine ⟨Son18Ab.V, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro h
    have htop := LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := ℂ) (L := Son18Ab.V)
    have hne : (⊤ : LieIdeal ℂ Son18Ab.V) ≠ ⊥ := by
      intro h0
      have := (LieSubmodule.eq_bot_iff _).1 h0 (Pi.single 0 1) trivial
      have h1 := congrFun this 0
      simp at h1
    have : ∃ I : LieIdeal ℂ Son18Ab.V, IsAtom I := by
      by_contra hc
      push Not at hc
      apply hne
      rw [← htop]
      have : {I : LieIdeal ℂ Son18Ab.V | IsAtom I} = ∅ := by
        ext I; simpa using hc I
      rw [this, sSup_empty]
    obtain ⟨I, hI⟩ := this
    exact LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI
      ⟨fun x y => Subtype.ext (Son18Ab.br x.1 y.1)⟩
  · have : LieModule.maxTrivSubmodule ℂ Son18Ab.V (Son18Ab.V ⊗[ℂ] (Son18Ab.V ⊗[ℂ] Son18Ab.V)) = ⊤ := by
      refine eq_top_iff.2 fun m _ => ?_
      rw [LieModule.mem_maxTrivSubmodule]
      intro x
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction b using TensorProduct.induction_on with
        | zero => simp
        | tmul b c => simp [Son18Ab.br]
        | add p q hp hq => simp [TensorProduct.tmul_add, hp, hq]
      | add p q hp hq => simp [hp, hq]
    rw [this]
    show Module.finrank ℂ ((⊤ : LieSubmodule ℂ Son18Ab.V (Son18Ab.V ⊗[ℂ] (Son18Ab.V ⊗[ℂ] Son18Ab.V))).toSubmodule) = 8
    rw [LieSubmodule.top_toSubmodule, finrank_top]
    simp [Module.finrank_tensorProduct]
