import OMAStatements.S_mo_453607

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have hd : (OMA.S_mo_453607.rays i).det = -1 := by
    simp [OMA.S_mo_453607.rays, Matrix.det_fin_two_of]
  refine ⟨hd, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hd]
  simp
