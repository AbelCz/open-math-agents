import OMAStatements.S_mo_404537
import Mathlib

open Matrix MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  classical
  intro n F _ _ hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hrange : (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range =
      ((SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* GL (Fin n) F).range).map
        ProjGenLinGroup.mk := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with
      | H s => exact ⟨SpecialLinearGroup.toGL s, ⟨s, rfl⟩, rfl⟩
    · rintro ⟨g, ⟨s, rfl⟩, rfl⟩
      exact ⟨QuotientGroup.mk s, rfl⟩
  have hsup : (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* GL (Fin n) F).range ⊔
      Subgroup.center (GL (Fin n) F) =
      ((powMonoidHom n : Fˣ →* Fˣ).range).comap GeneralLinearGroup.det := by
    apply le_antisymm
    · apply sup_le
      · rintro g ⟨s, rfl⟩
        rw [Subgroup.mem_comap, SpecialLinearGroup.coeToGL_det]
        exact one_mem _
      · intro g hg
        rw [GeneralLinearGroup.center_eq_range_scalar] at hg
        obtain ⟨u, rfl⟩ := hg
        rw [Subgroup.mem_comap, GeneralLinearGroup.det_scalar, Fintype.card_fin]
        exact ⟨u, rfl⟩
    · intro g hg
      rw [Subgroup.mem_comap] at hg
      obtain ⟨u, hu⟩ := hg
      rw [powMonoidHom_apply] at hu
      have hdet : GeneralLinearGroup.det (g * (GeneralLinearGroup.scalar (Fin n) u)⁻¹) = 1 := by
        rw [map_mul, map_inv, GeneralLinearGroup.det_scalar, Fintype.card_fin, hu, mul_inv_cancel]
      have hmem : g * (GeneralLinearGroup.scalar (Fin n) u)⁻¹ ∈
          (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* GL (Fin n) F).range := by
        refine ⟨⟨(g * (GeneralLinearGroup.scalar (Fin n) u)⁻¹ : GL (Fin n) F).val, ?_⟩, ?_⟩
        · exact congrArg Units.val hdet
        · exact Units.ext rfl
      have hz : GeneralLinearGroup.scalar (Fin n) u ∈ Subgroup.center (GL (Fin n) F) := by
        rw [GeneralLinearGroup.center_eq_range_scalar]
        exact ⟨u, rfl⟩
      have := Subgroup.mul_mem_sup hmem hz
      rwa [inv_mul_cancel_right] at this
  rw [hrange, Subgroup.index_map,
    MonoidHom.range_eq_top_of_surjective _ ProjGenLinGroup.mk_surjective, Subgroup.index_top,
    mul_one, ProjGenLinGroup.ker_mk, hsup]
  have h := Subgroup.index_comap_of_surjective (H := (powMonoidHom n : Fˣ →* Fˣ).range)
    (f := (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ)) GeneralLinearGroup.det_surjective
  refine h.trans ?_
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, Fintype.card_units,
    Nat.gcd_comm]
