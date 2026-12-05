import OMAStatements.S_mo_430534

open Matrix OMA.S_mo_430534 in
theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases h : objective (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = f 1 1
  · refine ⟨-1, 1, 1, -1, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first
        | (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
        | (intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    · intro h2
      rw [← h] at h2
      simp [objective, Fin.sum_univ_two] at h2
      norm_num at h2
  · exact ⟨1, 1, 1, 1, ⟨by simp, by simp, fun i j hij => by simp [Matrix.one_apply]; omega, by simp, by simp⟩, h⟩
