import OMAStatements.S_mo_428636

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun i => inferInstance, fun z => D.ι_jointly_surjective z, ?_, ?_⟩
  · intro i j x y
    rw [D.ι_eq_iff]
    rfl
  · intro Y g hg
    have hc : ∀ b : (MultispanShape.prod D.J).L, D.diagram.fst b ≫ g b.1 = D.diagram.snd b ≫ g b.2 := by
      rintro ⟨i, j⟩
      exact hg i j
    refine ⟨Multicoequalizer.desc D.diagram Y g hc, ?_, ?_⟩
    · intro i
      exact Multicoequalizer.π_desc D.diagram Y g hc i
    · intro h hh
      apply Multicoequalizer.hom_ext
      intro i
      exact (hh i).trans (Multicoequalizer.π_desc D.diagram Y g hc i).symm
