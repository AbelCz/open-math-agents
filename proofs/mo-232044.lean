import OMAStatements.S_mo_232044

-- Problem: mapping cone
-- Credit: @AbelCz
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have h1 := Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT
  have h2 : Limits.IsZero ((HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone f)) ↔
      Nonempty (Homotopy (𝟙 (CochainComplex.mappingCone f)) 0) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    constructor
    · intro h
      have h' : (HomotopyCategory.quotient _ _).map (𝟙 (CochainComplex.mappingCone f)) =
          (HomotopyCategory.quotient _ _).map 0 := by
        rw [Functor.map_zero]; simpa using h
      exact ⟨HomotopyCategory.homotopyOfEq _ _ h'⟩
    · rintro ⟨hh⟩
      have := HomotopyCategory.eq_of_homotopy _ _ hh
      simpa using this
  rw [← h2]
  refine Iff.trans ?_ h1.symm
  constructor
  · rintro ⟨e, rfl⟩
    exact (HomotopyCategory.isoOfHomotopyEquiv e).isIso_hom
  · intro hi
    haveI : IsIso ((HomotopyCategory.quotient _ _).map f) := hi
    let g : D ⟶ C := Quot.out (inv ((HomotopyCategory.quotient _ _).map f))
    have hg : (HomotopyCategory.quotient _ _).map g = inv ((HomotopyCategory.quotient _ _).map f) := by
      exact HomotopyCategory.quotient_map_out _
    refine ⟨⟨f, g, HomotopyCategory.homotopyOfEq _ _ ?_, HomotopyCategory.homotopyOfEq _ _ ?_⟩, rfl⟩
    · rw [(HomotopyCategory.quotient _ _).map_comp, (HomotopyCategory.quotient _ _).map_id, hg]; exact IsIso.hom_inv_id _
    · rw [(HomotopyCategory.quotient _ _).map_comp, (HomotopyCategory.quotient _ _).map_id, hg]; exact IsIso.inv_hom_id _
