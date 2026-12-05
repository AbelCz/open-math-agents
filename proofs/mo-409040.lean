import OMAStatements.S_mo_409040

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero E₂ 
  have hker : A.range = E₂.ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp [E₂, hzero x]
    · intro hy
      have hy2 : (E y).2 = 0 := by simpa [E₂] using hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, E.injective ?_⟩
      exact Prod.ext hx (by rw [hzero x, hy2])
  refine ⟨hker, ?_, ?_⟩
  · apply LinearIndependent.of_comp E.toLinearMap
    have h1 : LinearIndependent ℝ (fun i : Fin r => ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ))) := by
      have := (Pi.basisFun ℝ (Fin r)).linearIndependent.map' (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ))
        (LinearMap.ker_eq_bot_of_injective (LinearMap.inl_injective))
      simpa [Function.comp_def] using this
    simpa [Function.comp_def] using h1
  · rw [hker]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [E₂]
    · intro y hy
      have hy2 : (E y).2 = 0 := by simpa [E₂] using hy
      have hE : E y = ∑ i, (E y).1 i • ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ)) := by
        ext j
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [hy2, Prod.snd_sum]
      have : y = ∑ i, (E y).1 i • E.symm ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ)) := by
        apply E.injective
        rw [map_sum]
        simp only [map_smul, LinearEquiv.apply_symm_apply]
        exact hE
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
