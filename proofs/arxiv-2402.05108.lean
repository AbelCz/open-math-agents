import OMAStatements.S_arxiv_2402_05108
open OMA.S_arxiv_2402_05108

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_05108.main := by
  intro τ τhat hτ hτh
  constructor
  · constructor
    · rintro ⟨s, hs⟩
      have h := congrArg Matrix.det hs
      simp only [rankThreeProduct, Matrix.det_mul, Matrix.det_one] at h
      simp [Matrix.det_fin_three] at h
      exact h
    · rintro rfl
      refine ⟨![1, 0, 1, 0, 1, -1, 0, -1, 0, -1], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rankThreeProduct, Matrix.mul_apply, Fin.sum_univ_three]
  · constructor
    · rintro ⟨t, ht⟩
      have h := congrArg Matrix.det ht
      simp only [rankTwoProduct, Matrix.det_mul, Matrix.det_one] at h
      simp [Matrix.det_fin_two] at h
      exact h
    · rintro rfl
      refine ⟨![1, -1, 1, 0, 0], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rankTwoProduct, Matrix.mul_apply, Fin.sum_univ_two]
