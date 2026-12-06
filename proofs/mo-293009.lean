import OMAStatements.S_mo_293009

open OMA.S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (inferInstance : IsSimpleModule A V)
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  let e' : V ≃ₗ[ℂ] (A ⧸ m) := e.restrictScalars ℂ
  haveI : FiniteDimensional ℂ (A ⧸ m) := LinearEquiv.finiteDimensional e'
  haveI : Algebra.IsIntegral ℂ (A ⧸ m) := Algebra.IsIntegral.of_finite ℂ _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ m)
  have h1 : Module.finrank ℂ (A ⧸ m) = 1 := by
    rw [finrank_eq_one_iff_of_nonzero' (1 : A ⧸ m) one_ne_zero]
    intro w
    obtain ⟨c, hc⟩ := hb.2 w
    exact ⟨c, by rw [Algebra.smul_def]; simpa using hc⟩
  rw [e'.finrank_eq]; exact h1
