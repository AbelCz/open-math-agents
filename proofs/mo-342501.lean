import OMAStatements.S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨e, he⟩ := hf 1
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ e, ?_, (ContinuousLinearMap.toSpanSingleton ℝ e).uniformContinuous⟩
  intro t
  simp [he]
