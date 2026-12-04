import OMAStatements.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h12
  have hp : 0 < β₁ - 1 := by linarith
  have hd : 0 < (β₂ - 1) - (β₁ - 1) := by linarith
  refine ⟨max ((40 : ℝ) ^ (1 / (β₁ - 1))) ((40 : ℝ) ^ (1 / ((β₂ - 1) - (β₁ - 1)))),
    le_max_of_le_left (Real.one_le_rpow (by norm_num) (by positivity)), ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N :=
    le_trans (le_max_of_le_left (Real.one_le_rpow (by norm_num) (by positivity))) hN
  have hN0 : 0 < N := by linarith
  have hP : 40 ≤ N ^ (β₁ - 1) := by
    calc (40 : ℝ) = ((40 : ℝ) ^ (1 / (β₁ - 1))) ^ (β₁ - 1) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
      _ ≤ N ^ (β₁ - 1) :=
          Real.rpow_le_rpow (by positivity) (le_trans (le_max_left _ _) hN) hp.le
  have hD : 40 ≤ N ^ ((β₂ - 1) - (β₁ - 1)) := by
    calc (40 : ℝ) = ((40 : ℝ) ^ (1 / ((β₂ - 1) - (β₁ - 1)))) ^ ((β₂ - 1) - (β₁ - 1)) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
      _ ≤ N ^ ((β₂ - 1) - (β₁ - 1)) :=
          Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hN) hd.le
  have hQ : N ^ (β₂ - 1) = N ^ (β₁ - 1) * N ^ ((β₂ - 1) - (β₁ - 1)) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have e1 : (N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * a ^ (β₁ - 1) := Real.mul_rpow hN0.le ha.le
  have e2 : (N * N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * N ^ (β₁ - 1) * a ^ (β₁ - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have e3 : (N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * a ^ (β₂ - 1) := Real.mul_rpow hN0.le ha.le
  have e4 : (N * N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * N ^ (β₂ - 1) * a ^ (β₂ - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have hA : 0 < a ^ (β₁ - 1) := Real.rpow_pos_of_pos ha _
  have hB : 0 < a ^ (β₂ - 1) := Real.rpow_pos_of_pos ha _
  have hb1 : 0 < β₁ := by linarith
  have hb2 : 0 < β₂ := by linarith
  simp only [linearization, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  rw [e1, e2, e3, e4, hQ]
  generalize N ^ (β₁ - 1) = P at *
  generalize N ^ ((β₂ - 1) - (β₁ - 1)) = D at *
  generalize a ^ (β₁ - 1) = A at *
  generalize a ^ (β₂ - 1) = B at *
  have hP0 : 0 < P := by linarith
  have hD0 : 0 < D := by linarith
  have t1 : 0 ≤ P ^ 3 * D * (D - 40) := by
    have : 0 ≤ D - 40 := by linarith
    positivity
  have t2 : 0 ≤ P ^ 2 * D ^ 2 * (P - 40) := by
    have : 0 ≤ P - 40 := by linarith
    positivity
  have t3 : 0 ≤ P * (P ^ 2 * D ^ 2 - 40) := by
    have h1 : 40 * 40 ≤ P * D := mul_le_mul hP hD (by norm_num) hP0.le
    have : 0 ≤ P ^ 2 * D ^ 2 - 40 := by nlinarith
    positivity
  have hk : 0 ≤ P * (P * D) * (P * D) / 10 - P * P * (P * D) - (P * D) * (P * D) + P * P +
      P * D - P := by
    nlinarith [mul_pos hP0 hD0, mul_pos hP0 hP0, pow_pos hP0 3, pow_pos hD0 2]
  have hpos : 0 ≤ β₁ * β₂ * (A * B) := by positivity
  nlinarith [mul_nonneg hpos hk]
