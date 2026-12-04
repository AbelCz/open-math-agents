import OMAStatements.S_mo_275039

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, _, _, _, A, _, _, _, h⟩
  refine h ∅ 0 id id isOpen_empty (fun y hy => absurd hy (Set.notMem_empty y)) ?_
  refine ⟨contDiffOn_id, contDiffOn_id, ?_, ?_⟩
  · constructor
    · intro x _; rfl
    · intro y hy; exact absurd hy (Set.notMem_empty y)
  · intro x _
    have : LinearMap.toMatrix' (fderiv ℝ (id : OMA.S_mo_275039.E n → OMA.S_mo_275039.E n) x).toLinearMap = 1 := by
      simp
    rw [this]
    exact one_mem _
