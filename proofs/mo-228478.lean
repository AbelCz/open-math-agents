import OMAStatements.S_mo_228478

open OMA.S_mo_228478

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  have hf : ⌊(49 / 100 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]; constructor <;> norm_num
  have hr : round (49 / 100 : ℝ) = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> norm_num
  have hn1 : nrm ((1, 0) : ℝ × ℝ) = 1 := by simp [nrm, dot]
  have hn2 : nrm ((1 / 2, 1) : ℝ × ℝ) = Real.sqrt (5 / 4) := by
    have e : dot ((1 / 2, 1) : ℝ × ℝ) (1 / 2, 1) = 5 / 4 := by simp [dot]; norm_num
    simp only [nrm, e]
  have hmax : max (nrm ((1, 0) : ℝ × ℝ)) (nrm ((1 / 2, 1) : ℝ × ℝ)) = Real.sqrt (5 / 4) := by
    rw [hn1, hn2]
    apply max_eq_right
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hz : nrm ((0 : ℝ) • ((1, 0) : ℝ × ℝ) + (0 : ℝ) • ((1 / 2, 1) : ℝ × ℝ) -
      ((49 / 100 : ℝ) • ((1, 0) : ℝ × ℝ) + (49 / 100 : ℝ) • ((1 / 2, 1) : ℝ × ℝ)))
      = Real.sqrt (0.7803250000) := by
    simp only [nrm, dot]
    congr 1
    simp
    norm_num
  have hlt : 1 / 2 * Real.sqrt 2 * Real.sqrt (5 / 4) < Real.sqrt (0.7803250000) := by
    rw [Real.lt_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨(1, 0), (1 / 2, 1), (49 / 100 : ℝ) • ((1, 0) : ℝ × ℝ) + (49 / 100 : ℝ) • ((1 / 2, 1) : ℝ × ℝ),
    49 / 100, 49 / 100, ?_, rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · norm_num
    · simp only [dot]; norm_num
    · simp only [dot]; norm_num
  · rw [hf, hmax]
    push_cast
    rw [hz]; exact hlt
  · rw [hr, hmax]
    push_cast
    rw [hz]; exact hlt
