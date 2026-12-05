import OMAStatements.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have h1 := h 0 0 (by simp)
  have h2 : HasSum (fun n : ℕ => OMA.S_mo_83889.L n 0 * (0 : ℝ) ^ n) (1 : ℝ) := by
    have := hasSum_single (f := fun n : ℕ => OMA.S_mo_83889.L n 0 * (0 : ℝ) ^ n) 0
      (fun n hn => by simp [hn])
    simpa [OMA.S_mo_83889.L] using this
  have := h1.unique h2
  norm_num at this
