import OMAStatements.S_arxiv_2610_34398

open CategoryTheory OMA.S_arxiv_2610_34398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  obtain ⟨hT0, hlift⟩ := hg
  refine ⟨⟨T₀, hT0, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have hsurj : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp hp
  obtain ⟨y, hy⟩ := hsurj (h (1 : R))
  obtain ⟨v', hv'⟩ := hlift Y hY (ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y))
  refine ⟨v' ≫ p, ?_⟩
  rw [← Category.assoc, hv']
  ext : 1
  apply LinearMap.ext_ring
  simp [hy]
