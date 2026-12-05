import OMAStatements.S_mo_331719

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  have hF : ∀ z : ℂ × ℂ, HasFDerivAt F
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((ContinuousLinearMap.snd ℂ ℂ ℂ) +
        (2 * z.1 ^ 1 : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ))) z := by
    intro z
    refine (hasFDerivAt_fst).prodMk ?_
    exact (hasFDerivAt_snd).add ((hasFDerivAt_fst).pow 2 |>.congr_fderiv (by simp))
  have hφ : ∀ z : ℂ × ℂ, HasFDerivAt φ
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((ContinuousLinearMap.snd ℂ ℂ ℂ) -
        (2 * z.1 ^ 1 : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ))) z := by
    intro z
    refine (hasFDerivAt_fst).prodMk ?_
    exact (hasFDerivAt_snd).sub ((hasFDerivAt_fst).pow 2 |>.congr_fderiv (by simp))
  refine ⟨fun z => (hF z).differentiableAt, fun z => (hφ z).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F]
  · simp [φ]
  · rw [(hF 0).fderiv]; ext <;> simp
  · rw [(hφ 0).fderiv]; ext <;> simp
  · intro z; simp [F, φ]
