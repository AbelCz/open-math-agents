import OMAStatements.S_mo_440930
import Mathlib

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Fab3

abbrev C := ModuleCat.{0} ℚ

noncomputable def scalarIso (X : C) : X ≅ X where
  hom := (2 : ℚ) • 𝟙 X
  inv := (2⁻¹ : ℚ) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    norm_num
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    norm_num

noncomputable def twist {D : Type 1} [Category.{0} D] (F : D ⥤ C) : F ≅ F :=
  NatIso.ofComponents (fun X => scalarIso (F.obj X)) (by
    intro X Y f
    simp [scalarIso, Linear.smul_comp, Linear.comp_smul])

theorem unit_id_ne : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h
  have h1 := congrArg (fun g : (𝟙_ C) ⟶ (𝟙_ C) => g.hom (1 : ℚ)) h
  simp at h1
  exact one_ne_zero (α := ℚ) h1

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_440930.main := by
  refine ⟨Fab3.C, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  refine ⟨associatorNatIso Fab3.C ≪≫ Fab3.twist _, leftUnitorNatIso Fab3.C,
    𝟙_ Fab3.C, 𝟙_ Fab3.C, ?_⟩
  intro h
  have h2 : ((α_ (𝟙_ Fab3.C) (𝟙_ Fab3.C) (𝟙_ Fab3.C)).hom ≫
      ((2 : ℚ) • 𝟙 (𝟙_ Fab3.C ⊗ 𝟙_ Fab3.C ⊗ 𝟙_ Fab3.C))) ≫
      𝟙_ Fab3.C ◁ (λ_ (𝟙_ Fab3.C)).hom = (ρ_ (𝟙_ Fab3.C)).hom ▷ 𝟙_ Fab3.C := h
  rw [Category.assoc, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    MonoidalCategory.triangle] at h2
  set f := (ρ_ (𝟙_ Fab3.C)).hom ▷ (𝟙_ Fab3.C) with hf
  have h' : ((2 : ℚ) - 1) • f = 0 := by
    rw [sub_smul, h2, one_smul, sub_self]
  have hf0 : f = 0 := by
    have : ((2 : ℚ) - 1) = 1 := by norm_num
    rwa [this, one_smul] at h'
  have h1 : 𝟙 (𝟙_ Fab3.C ⊗ 𝟙_ Fab3.C) = 0 := by
    have e1 : inv f ≫ f = 𝟙 _ := IsIso.inv_hom_id f
    have e2 : inv f ≫ f = inv f ≫ 0 := congrArg (fun g => inv f ≫ g) hf0
    rw [← e1, e2, comp_zero]
  have h2 : 𝟙 (𝟙_ Fab3.C) = 0 := by
    calc 𝟙 (𝟙_ Fab3.C) = (λ_ (𝟙_ Fab3.C)).inv ≫ 𝟙 (𝟙_ Fab3.C ⊗ 𝟙_ Fab3.C) ≫
          (λ_ (𝟙_ Fab3.C)).hom := by simp
      _ = 0 := by rw [h1]; simp
  exact Fab3.unit_id_ne h2
