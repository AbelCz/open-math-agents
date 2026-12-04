import OMAStatements.S_mo_248550
import Mathlib

namespace Fab3
open CategoryTheory CategoryTheory.Limits

universe u v w

theorem surj (C : Type u) [Category.{v} C] :
    Function.Surjective (toSkeleton : C → Skeleton C) := fun q => Quotient.exists_rep q

theorem part1 (C : Type u) [Category.{v} C] :
    Small.{w} (Skeleton C) ↔
      (∃ (ι : Type w) (X : ι → C), ∀ Y : C, ∃ i, Nonempty (X i ≅ Y)) := by
  constructor
  · intro hs
    refine ⟨Shrink.{w} (Skeleton C), fun i => (fromSkeleton C).obj ((equivShrink _).symm i), ?_⟩
    intro Y
    refine ⟨equivShrink _ (toSkeleton Y), ?_⟩
    show Nonempty ((fromSkeleton C).obj ((equivShrink _).symm (equivShrink _ (toSkeleton Y))) ≅ Y)
    rw [Equiv.symm_apply_apply]
    exact ⟨fromSkeletonToSkeletonIso Y⟩
  · rintro ⟨ι, X, hX⟩
    apply small_of_surjective (f := fun i : ι => toSkeleton (X i))
    intro q
    obtain ⟨Y, rfl⟩ := surj C q
    obtain ⟨i, ⟨e⟩⟩ := hX Y
    exact ⟨i, Quotient.sound ⟨e⟩⟩

theorem part2 (C : Type u) [Category.{v} C] :
    Small.{w} C ↔ Small.{w} (Skeleton C) ∧
      ∀ Y : C, Small.{w} {X : C // Nonempty (X ≅ Y)} := by
  constructor
  · intro hs
    exact ⟨small_of_surjective (surj C), fun Y => inferInstance⟩
  · rintro ⟨h1, h2⟩
    haveI : ∀ q : Skeleton C, Small.{w} {X : C // toSkeleton X = q} := by
      intro q
      haveI := h2 ((fromSkeleton C).obj q)
      apply small_of_injective
        (f := fun x : {X : C // toSkeleton X = q} =>
          (⟨x.1, toSkeleton_eq_iff.mp x.2⟩ : {X : C // Nonempty (X ≅ (fromSkeleton C).obj q)}))
      intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext h
    exact small_of_surjective (Equiv.sigmaFiberEquiv (toSkeleton : C → Skeleton C)).surjective

theorem part3a : HasPullbacks Ordinal.{w} := by
  haveI : ∀ {X Y Z : Ordinal.{w}} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
    intro X Y Z f g
    exact ⟨⟨⟨PullbackCone.mk (homOfLE (inf_le_left : X ⊓ Y ≤ X)) (homOfLE (inf_le_right : X ⊓ Y ≤ Y))
        (Subsingleton.elim _ _),
      PullbackCone.IsLimit.mk _ (fun s => homOfLE (le_inf (leOfHom s.fst) (leOfHom s.snd)))
        (fun s => Subsingleton.elim _ _) (fun s => Subsingleton.elim _ _)
        (fun s m _ _ => Subsingleton.elim _ _)⟩⟩⟩
  exact hasPullbacks_of_hasLimit_cospan _

theorem part3b : ¬ Small.{w} (Skeleton Ordinal.{w}) := by
  intro h
  apply not_small_ordinal.{w, w}
  apply small_of_injective (f := (toSkeleton : Ordinal.{w} → Skeleton Ordinal.{w}))
  intro a b hab
  exact (Quotient.exact hab).some.to_eq

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_248550.main := by
  refine ⟨fun C _ _ => Fab3.part1 C, fun C _ => Fab3.part2 C, inferInstance, Fab3.part3a,
    Fab3.part3b⟩
