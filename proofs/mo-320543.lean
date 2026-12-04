import OMAStatements.S_mo_320543
import Mathlib

open CategoryTheory Limits ModuleCat Algebra.TensorProduct

namespace OMA.S_mo_320543

universe u

lemma isZero_of_subsingleton_ring {R : Type u} [Ring R] [Subsingleton R]
    (M : ModuleCat.{u} R) : IsZero M := by
  haveI : Subsingleton M := Module.subsingleton R M
  exact ModuleCat.isZero_of_subsingleton M

lemma aux : ¬ (type_of% @OMA.S_mo_320543.main.{u}) := by
  intro h
  have key := h (ULift.{u} ℚ) PUnit.{u+1} (by
      intro B C _ _ ⟨e⟩
      left
      exact ⟨fun a b => by
        have : e.symm (a, 0) = e.symm (b, 0) := Subsingleton.elim _ _
        have := e.symm.injective this
        simpa using this⟩)
    ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      ⟨(isZero_of_subsingleton_ring _).iso (isZero_of_subsingleton_ring _)⟩⟩
  obtain ⟨W, hW, _⟩ := key
  have : Subsingleton (TensorProduct (ULift.{u} ℚ) PUnit.{u+1} (MulOpposite PUnit.{u+1})) :=
    ⟨fun a b => by
      have h1 : (1 : TensorProduct (ULift.{u} ℚ) PUnit.{u+1} (MulOpposite PUnit.{u+1})) = 0 := by
        rw [Algebra.TensorProduct.one_def]
        have : (1 : PUnit.{u+1}) = 0 := Subsingleton.elim _ _
        rw [this, TensorProduct.zero_tmul]
      rw [← mul_one a, ← mul_one b, h1, mul_zero, mul_zero]⟩
  exact hW.1 (isZero_of_subsingleton_ring W)

end OMA.S_mo_320543

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320543.main) := OMA.S_mo_320543.aux
