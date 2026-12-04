import OMAStatements.S_arxiv_2607_17210

open scoped InnerProductSpace in
open OMA.S_arxiv_2607_17210 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXY
  have h1 : ⟪E, X⟫_ℝ = ⟪X, E⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪E, Y⟫_ℝ = ⟪Y, E⟫_ℝ := real_inner_comm _ _
  simp only [directionalCurvature, inner_add_left, inner_sub_left, real_inner_smul_left,
    hX, hY, hXY, hYX, h1, h2]
  ring
