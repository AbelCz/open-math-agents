import OMAStatements.S_mo_417553
import Mathlib

open CategoryTheory

universe v u

theorem OMA.aux {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ C) (G : B ⥤ C) [F.Full] [F.Faithful] [G.Full] [G.Faithful] :
    let U := F.essImage ⊔ G.essImage
    let I := F.essImage ⊓ G.essImage
    F.toEssImage.IsEquivalence ∧ G.toEssImage.IsEquivalence ∧
    U.IsClosedUnderIsomorphisms ∧ I.IsClosedUnderIsomorphisms ∧
    (∀ (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms],
      (Nonempty (Σ H : U.FullSubcategory ⥤ P.FullSubcategory, H ⋙ P.ι ≅ U.ι) ↔
        (Nonempty (Σ H : A ⥤ P.FullSubcategory, H ⋙ P.ι ≅ F) ∧
         Nonempty (Σ H : B ⥤ P.FullSubcategory, H ⋙ P.ι ≅ G)))) ∧
    (∀ P : ObjectProperty C, P ≤ I ↔ P ≤ F.essImage ∧ P ≤ G.essImage) := by
  intro U I
  have hFU : F.essImage ≤ U := le_sup_left
  have hGU : G.essImage ≤ U := le_sup_right
  refine ⟨inferInstance, inferInstance, ⟨?_⟩, ⟨?_⟩, ?_, fun P => le_inf_iff⟩
  · intro X Y e hX
    rcases hX with hX | hX
    · exact Or.inl (F.essImage.prop_of_iso e hX)
    · exact Or.inr (G.essImage.prop_of_iso e hX)
  · intro X Y e hX
    exact ⟨F.essImage.prop_of_iso e hX.1, G.essImage.prop_of_iso e hX.2⟩
  · intro P _
    constructor
    · rintro ⟨H, e⟩
      refine ⟨⟨⟨U.lift F (fun a => hFU _ (F.obj_mem_essImage a)) ⋙ H, ?_⟩⟩,
        ⟨⟨U.lift G (fun b => hGU _ (G.obj_mem_essImage b)) ⋙ H, ?_⟩⟩⟩
      · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ U.liftCompιIso F _
      · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ U.liftCompιIso G _
    · rintro ⟨⟨HA, eA⟩, ⟨HB, eB⟩⟩
      have hF : F.essImage ≤ P := by
        rintro X ⟨a, ⟨i⟩⟩
        exact P.prop_of_iso (eA.app a ≪≫ i) (HA.obj a).property
      have hG : G.essImage ≤ P := by
        rintro X ⟨b, ⟨i⟩⟩
        exact P.prop_of_iso (eB.app b ≪≫ i) (HB.obj b).property
      have hU : U ≤ P := sup_le hF hG
      exact ⟨⟨ObjectProperty.ιOfLE hU, ObjectProperty.ιOfLECompιIso hU⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_417553.main := by
  intro A B C _ _ _ F G _ _ _ _
  exact OMA.aux F G
