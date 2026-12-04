import OMAStatements.S_arxiv_2210_09051

-- Problem: Unipotent Elements and Twisting in Link Homology
-- Upstream: formal-conjectures statements/arxiv-2210.09051.lean:0 (declaration OMA.S_arxiv_2210_09051.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨h0, h1, hd⟩ := hA
    rw [Matrix.det_fin_two] at hd
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_arxiv_2210_09051.twist, OMA.S_arxiv_2210_09051.corner, h0]
    · simp [OMA.S_arxiv_2210_09051.twist, OMA.S_arxiv_2210_09051.corner, h1]
      norm_num
    · rw [Matrix.det_fin_two]
      simp [OMA.S_arxiv_2210_09051.twist, OMA.S_arxiv_2210_09051.corner, h0, h1]
      rw [h0] at hd
      linear_combination hd
  · intro A hA
    obtain ⟨h0, h1, hd⟩ := hA
    rw [Matrix.det_fin_two] at hd
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_arxiv_2210_09051.untwist, OMA.S_arxiv_2210_09051.corner, h0]
    · simp [OMA.S_arxiv_2210_09051.untwist, OMA.S_arxiv_2210_09051.corner, h1]
      norm_num
    · rw [Matrix.det_fin_two]
      simp [OMA.S_arxiv_2210_09051.untwist, OMA.S_arxiv_2210_09051.corner, h0, h1]
      rw [h0] at hd
      linear_combination hd
  · intro A _
    simp [OMA.S_arxiv_2210_09051.untwist, OMA.S_arxiv_2210_09051.twist]
  · intro A _
    simp [OMA.S_arxiv_2210_09051.untwist, OMA.S_arxiv_2210_09051.twist]
  · intro b x hA
    obtain ⟨h0, _, _⟩ := hA
    simp [OMA.S_arxiv_2210_09051.upper, OMA.S_arxiv_2210_09051.lower] at h0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_arxiv_2210_09051.twist, OMA.S_arxiv_2210_09051.corner,
        OMA.S_arxiv_2210_09051.upper, OMA.S_arxiv_2210_09051.lower, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact Or.inl h0 | linear_combination (1 : ℂ) * h0 | linear_combination (-1 : ℂ) * h0
