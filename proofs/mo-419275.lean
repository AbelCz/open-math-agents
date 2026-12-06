import OMAStatements.S_mo_419275
theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW had hind
  refine ⟨fun t => MeasureTheory.stronglyMeasurable_const, fun t ω => rfl, ?_⟩
  intro h
  have h1 := h 1
  have hbot : (MeasureTheory.Filtration.natural (m := inferInstance) (OMA.S_mo_419275.zeroProcess Ω)
        (fun _ => MeasureTheory.stronglyMeasurable_const)) 1 = ⊥ := by
    show (⨆ j ≤ (1 : NNReal), MeasurableSpace.comap (OMA.S_mo_419275.zeroProcess Ω j) inferInstance) = ⊥
    apply le_antisymm _ bot_le
    refine iSup₂_le fun j _ => ?_
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    by_cases h0 : (0:ℝ) ∈ t
    · have : (OMA.S_mo_419275.zeroProcess Ω j ⁻¹' t) = Set.univ := by
        ext ω; simp [OMA.S_mo_419275.zeroProcess, h0]
      rw [this]; exact MeasurableSpace.measurableSet_bot_iff.2 (Or.inr rfl)
    · have : (OMA.S_mo_419275.zeroProcess Ω j ⁻¹' t) = ∅ := by
        ext ω; simp [OMA.S_mo_419275.zeroProcess, h0]
      rw [this]; exact MeasurableSpace.measurableSet_bot_iff.2 (Or.inl rfl)
  have hm : @Measurable Ω ℝ ⊥ _ (W 1) := by
    have := (h 1).measurable
    rw [hbot] at this
    exact this
  have hlaw := hW.hasLaw_eval 1
  have key : ∀ A : Set ℝ, MeasurableSet A → MeasureTheory.volume A ≠ 0 → W 1 ⁻¹' A = Set.univ := by
    intro A hA hv
    have hb := MeasurableSpace.measurableSet_bot_iff.1 (hm hA)
    rcases hb with hb | hb
    · exfalso
      have hp : P (W 1 ⁻¹' A) = ProbabilityTheory.gaussianReal 0 1 A := by
        rw [← hlaw.map_eq, MeasureTheory.Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA]
      rw [hb] at hp
      have hz : ProbabilityTheory.gaussianReal 0 1 A = 0 := by simpa using hp.symm
      exact hv ((ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero) hz)
    · exact hb
  have h1 := key (Set.Iio 0) measurableSet_Iio (by simp)
  have h2 := key (Set.Ioi 0) measurableSet_Ioi (by simp)
  have hne : Nonempty Ω := by
    by_contra hh
    rw [not_nonempty_iff] at hh
    have := MeasureTheory.IsProbabilityMeasure.ne_zero P
    exact this (Subsingleton.elim _ _)
  obtain ⟨ω⟩ := hne
  have a : W 1 ω ∈ Set.Iio 0 := by rw [← Set.mem_preimage, h1]; trivial
  have b : W 1 ω ∈ Set.Ioi 0 := by rw [← Set.mem_preimage, h2]; trivial
  exact lt_asymm (show W 1 ω < 0 from a) (show 0 < W 1 ω from b)
