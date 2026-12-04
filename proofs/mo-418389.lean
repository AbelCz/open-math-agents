import OMAStatements.S_mo_418389
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

theorem OMA.aux : ∀ (C : Type u) [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u)),
    (∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J T.toFunctor) →
    (∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) →
    (∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      IsPullback (T.map (T.map f)) (T.μ.app X) (T.μ.app Y) (T.map f)) →
    (Comonad.comparison T.adj).IsEquivalence := by
  intro C _ T hconn hη _
  have h1 : PreservesLimitsOfShape (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) T.toFunctor :=
    hconn _
  have h2 : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    preservesLimitsOfShape_of_equiv (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm _
  have h3 : T.free.ReflectsIsomorphisms := by
    constructor
    intro X Y f hf
    have : IsIso (T.map f) := inferInstanceAs (IsIso (T.forget.map (T.free.map f)))
    exact (hη f).isIso_fst_of_isIso
  have h4 : Comonad.HasEqualizerOfIsCosplitPair T.free := ⟨fun _ _ => inferInstance⟩
  have h5 : Comonad.PreservesLimitOfIsCosplitPair T.free := by
    constructor
    intro A B f g _
    have : PreservesLimit (parallelPair f g) (T.free ⋙ T.forget) :=
      inferInstanceAs (PreservesLimit (parallelPair f g) T.toFunctor)
    exact preservesLimit_of_reflects_of_preserves T.free T.forget
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms T.adj).eqv

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T h1 h2 h3
  exact OMA.aux C T h1 h2 h3
