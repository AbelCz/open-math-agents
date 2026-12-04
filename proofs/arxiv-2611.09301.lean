import OMAStatements.S_arxiv_2611_09301

-- Problem: The enigma of locally Toeplitz matrices. I. Discrete Schrödinger operators with complex potential
-- Upstream: formal-conjectures statements/arxiv-2611.09301.lean:0 (declaration OMA.S_arxiv_2611_09301.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨by simp, fun _ => ?_, fun k _ => ?_⟩
  · simp [OMA.S_arxiv_2611_09301.energyBlock]
  · have hone : (1 : Fin (k + 2)) = Fin.succ 0 := rfl
    have hsub0 : (OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succAbove 0) = OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 1) := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero]
      unfold OMA.S_arxiv_2611_09301.energyBlock
      simp only [Fin.val_succ]
      have e : k + 2 - 1 - (i.val + 1) = k + 1 - 1 - i.val := by omega
      rw [e]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hsub1 : ((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
        (Fin.succAbove 1)).det = -(α : ℂ) * (OMA.S_arxiv_2611_09301.energyBlock V N α E k).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∀ i : Fin k, (OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
          (Fin.succAbove 1) i.succ 0 = 0 := by
        intro i
        rw [Matrix.submatrix_apply, hone, Fin.succ_succAbove_zero]
        simp [OMA.S_arxiv_2611_09301.energyBlock]
      have h0 : (OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
          (Fin.succAbove 1) 0 0 = -(α : ℂ) := by
        rw [Matrix.submatrix_apply, hone, Fin.succ_succAbove_zero]
        simp [OMA.S_arxiv_2611_09301.energyBlock]
      have hs : ((OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2)).submatrix Fin.succ
          (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ
          = OMA.S_arxiv_2611_09301.energyBlock V N α E k := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero, hone,
          Fin.succ_succAbove_succ, Fin.succAbove_zero]
        unfold OMA.S_arxiv_2611_09301.energyBlock
        simp only [Fin.val_succ]
        have e : k + 2 - 1 - (i.val + 1 + 1) = k - 1 - i.val := by omega
        rw [e]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [h0, hs]
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∀ j : Fin k, OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 j.succ.succ = 0 := by
      intro j
      simp [OMA.S_arxiv_2611_09301.energyBlock]
    have h00 : OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 0
        = E - V (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      unfold OMA.S_arxiv_2611_09301.energyBlock
      simp
    have h01 : OMA.S_arxiv_2611_09301.energyBlock V N α E (k + 2) 0 (Fin.succ 0) = -(α : ℂ) := by
      unfold OMA.S_arxiv_2611_09301.energyBlock
      simp
    rw [hsub0, h00, h01, ← hone, hsub1]
    simp [hrest]
    ring
