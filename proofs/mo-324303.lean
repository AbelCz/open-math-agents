import OMAStatements.S_mo_324303

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = 1 / 2 := by
    show ‖EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)‖ = 1 / 2
    rw [EuclideanSpace.norm_single]; norm_num
  refine ⟨fun y hy => ?_, fun y => (hasFDerivAt_id y).add_const w, ?_⟩
  · calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by rw [hw]; linarith
  · rintro ⟨φ, h1, h2⟩
    have a1 := h1 0 (by simp)
    have a2 := h2 0 (by simp)
    rw [a1] at a2
    have : w = 0 := by simpa using a2.symm
    rw [this] at hw
    simp at hw
