import OMAStatements.S_mo_192108

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_192108.main := by
  intro A _ _ _ _ _
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' (Subring.center A) A
  have hS := LinearMap.shortExact_shortComplexKer hf
  have hfree : Module.Free (Subring.center A) (LinearMap.ker f) :=
    Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun (Subring.center A) (Fin k))
      (LinearMap.ker f)).2
  have hP1 : Projective (f.shortComplexKer.X₁) := by
    show Projective (ModuleCat.of (Subring.center A) (LinearMap.ker f))
    rw [← IsProjective.iff_projective]
    infer_instance
  have hP2 : Projective (f.shortComplexKer.X₂) := by
    show Projective (ModuleCat.of (Subring.center A) (Fin k → Subring.center A))
    rw [← IsProjective.iff_projective]
    infer_instance
  have h1 : HasProjectiveDimensionLT f.shortComplexKer.X₁ 1 := inferInstance
  have h3 := (hS.hasProjectiveDimensionLT_X₃_iff 0 hP2).mpr h1
  have : HasProjectiveDimensionLE (ModuleCat.of (Subring.center A) A) 1 := h3
  have := (projectiveDimension_le_iff (ModuleCat.of (Subring.center A) A) 1).mpr this
  exact_mod_cast this
