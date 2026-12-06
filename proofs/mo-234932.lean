import OMAStatements.S_mo_234932

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have h : ∑ i ∈ S, c i • T (v i) = T (∑ i ∈ S, c i • v i) := by
    simp [map_sum, map_smul]
  rw [h]
  constructor
  · have := (T.symm : E →L[ℝ] E).le_opNorm (T (∑ i ∈ S, c i • v i))
    simpa using this
  · exact (T : E →L[ℝ] E).le_opNorm _
