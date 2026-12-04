import OMAStatements.S_arxiv_2604_27615

-- Problem: Monodromy action of mirror stops for toric Calabi-Yau surfaces
-- Upstream: formal-conjectures statements/arxiv-2604.27615.lean:0 (declaration OMA.S_arxiv_2604_27615.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hK : IsCompact (J ×ˢ A) := hJ.prod hA
  have hW : IsOpen (flow ⁻¹' Bᶜ) := hB.isClosed.isOpen_compl.preimage hflow
  have hKW : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    exact Set.disjoint_left.mp (h t ht) ⟨a, ha, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hW hKW
  refine ⟨δ, hδ, ?_⟩
  intro A' _ hd t ht
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩
  have h1 : infEDist y A < ENNReal.ofReal δ :=
    lt_of_le_of_lt (infEDist_le_hausdorffEDist_of_mem hy) hd
  obtain ⟨a, ha, hya⟩ := infEDist_lt_iff.mp h1
  have h2 : dist y a < δ := by
    rw [dist_edist]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (edist_ne_top _ _)).mp hya
  have h3 : (t, y) ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff]
    refine ⟨(t, a), ⟨ht, ha⟩, ?_⟩
    rw [Prod.dist_eq]
    simpa using h2
  exact hsub h3
