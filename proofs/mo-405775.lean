import OMAStatements.S_mo_405775
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

universe u v u' v'

private lemma eHomEquiv_id_whisker {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C] {Y L : C} (g : Y ⟶ L) :
    eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V g L = eHomEquiv V g := by
  have h := eHomEquiv_comp V g (𝟙 L)
  rw [Category.comp_id, eHomEquiv_id] at h
  conv_rhs => rw [h]
  unfold eHomWhiskerRight
  simp only [← Category.assoc]
  rw [leftUnitor_inv_naturality]
  simp [tensorHom_def']

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i F
  have key : ∀ (z : (c : Cᵒᵖ) × F.obj c) (g : z.1.unop ⟶ L),
      (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map g.op = eHomEquiv V g ≫ i.hom.app z.1 := by
    intro z g
    have hn := i.hom.naturality g.op
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (eHomEquiv V (𝟙 L) ≫ ·) hn.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ i.hom.app z.1) (eHomEquiv_id_whisker g)
  have key2 : ∀ (z : (c : Cᵒᵖ) × F.obj c) (g : z.1.unop ⟶ L),
      (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map g.op = z.2 ↔
        g = (eHomEquiv V).symm (z.2 ≫ i.inv.app z.1) := by
    intro z g
    rw [key z g, Equiv.eq_symm_apply]
    exact (Iso.eq_comp_inv (i.app z.1)).symm
  refine ⟨IsTerminal.ofUniqueHom (fun X => ?_) (fun X m => ?_)⟩
  · refine Quiver.Hom.op ⟨((eHomEquiv V).symm (X.unop.2 ≫ i.inv.app X.unop.1)).op, ?_⟩
    exact (key2 X.unop _).2 rfl
  · apply Quiver.Hom.unop_inj
    apply Subtype.ext
    apply Quiver.Hom.unop_inj
    exact (key2 X.unop m.unop.1.unop).1 m.unop.2
