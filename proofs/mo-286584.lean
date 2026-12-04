import OMAStatements.S_mo_286584
import Mathlib

open CategoryTheory Limits

universe w u v

theorem OMA.aux1 (J : Type w) [SmallCategory J]
    (D : Type u) [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D] :
    IsGrothendieckAbelian.{w} (J ⥤ D) := by
  have h1 : HasSeparator (Jᵒᵖᵒᵖ ⥤ D) := inferInstance
  have h2 : HasSeparator (J ⥤ D) :=
    HasSeparator.of_equivalence ((opOpEquivalence J).congrLeft (E := D))
  exact { ab5OfSize := ⟨fun K _ _ => inferInstance⟩, hasSeparator := h2 }

theorem OMA.aux2 (J : Type w) [SmallCategory J]
    (D : Type u) [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D]
    [EnoughProjectives D] : EnoughProjectives (J ⥤ D) := by
  refine { presentation := fun F => ?_ }
  let P : J → (J ⥤ D) := fun j => (evaluationLeftAdjoint D j).obj (Projective.over (F.obj j))
  have hP : ∀ j, Projective (P j) := fun j =>
    (evaluationAdjunctionRight D j).map_projective _ inferInstance
  let g : ∀ j, P j ⟶ F := fun j =>
    ((evaluationAdjunctionRight D j).homEquiv _ _).symm (Projective.π (F.obj j))
  have hc : HasColimitsOfShape (Discrete J) (J ⥤ D) := inferInstance
  have hc' : HasCoproduct P := inferInstance
  have hPP : Projective (∐ P) :=
    ⟨fun f e _ => ⟨Sigma.desc fun b => Projective.factorThru (Sigma.ι P b ≫ f) e,
      Sigma.hom_ext _ _ (fun b => by simp)⟩⟩
  suffices h : Epi (Sigma.desc g) from ⟨@ProjectivePresentation.mk _ _ _ (∐ P) hPP (Sigma.desc g) h⟩
  rw [NatTrans.epi_iff_epi_app]
  intro k
  have e : ((evaluationAdjunctionRight D k).unit.app (Projective.over (F.obj k))) ≫
      (Sigma.ι P k).app k ≫ (Sigma.desc g).app k = Projective.π (F.obj k) := by
    rw [← NatTrans.comp_app, Sigma.ι_desc]
    have := ((evaluationAdjunctionRight D k).homEquiv _ _).apply_symm_apply (Projective.π (F.obj k))
    rw [Adjunction.homEquiv_unit] at this
    exact this
  have : Epi (((evaluationAdjunctionRight D k).unit.app (Projective.over (F.obj k))) ≫
      (Sigma.ι P k).app k ≫ (Sigma.desc g).app k) := by rw [e]; infer_instance
  rw [← Category.assoc] at this
  exact @epi_of_epi _ _ _ _ _ _ _ this

theorem OMA.aux3 (J : Type w) [SmallCategory J] [Nonempty J]
    (D : Type u) [Category.{v} D] [Abelian D] [IsGrothendieckAbelian.{w} D]
    [EnoughProjectives (J ⥤ D)] : EnoughProjectives D := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine { presentation := fun X => ?_ }
  let Q : J ⥤ D := Projective.over ((Functor.const J).obj X)
  let f : Q ⟶ (Functor.const J).obj X := Projective.π _
  have hQ : Projective (colim.obj Q) := (colimConstAdj (J := J) (C := D)).map_projective _ inferInstance
  suffices h : Epi (colimit.desc Q ⟨X, f⟩) from ⟨@ProjectivePresentation.mk _ _ _ (colim.obj Q) hQ (colimit.desc Q ⟨X, f⟩) h⟩
  have e : colimit.ι Q j₀ ≫ colimit.desc Q ⟨X, f⟩ = f.app j₀ := colimit.ι_desc _ _
  have : Epi (colimit.ι Q j₀ ≫ colimit.desc Q ⟨X, f⟩) := by rw [e]; infer_instance
  exact @epi_of_epi _ _ _ _ _ _ _ this

theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  intro J _ _ D _ _ _
  have := OMA.aux1 J D
  exact ⟨inferInstance, fun _ => OMA.aux3 J D, fun _ => OMA.aux2 J D⟩
