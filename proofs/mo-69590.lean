import OMAStatements.S_mo_69590

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h1 : ν {f 0} = 1 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hf (measurableSet_singleton _)]
    exact Measure.dirac_apply_of_mem (by simp)
  have h2 : ((volume : Measure ℝ).comap Subtype.val) {f 0} = 0 := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp
  have h3 := hν h2
  rw [h1] at h3
  exact one_ne_zero h3
