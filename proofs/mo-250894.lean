import OMAStatements.S_mo_250894

open MeasureTheory in
open scoped ContDiff ENat in
theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC, hineq⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφd : ContDiff ℝ ∞ φ := φ.contDiff
  have hφc : HasCompactSupport φ := φ.hasCompactSupport
  set A : ℝ := ∫ x, φ x ^ 2 with hA
  set B : ℝ := ∫ x, deriv φ x ^ 2 with hB
  have hA0 : 0 < A := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ ?_ ?_
    · exact (hφd.continuous).pow 2
    · exact hφc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    · intro x; exact sq_nonneg _
    · simp [φ.one_of_mem_closedBall (x := 0) (by simp [φ])]
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  set l : ℝ := 1 + C * B / A with hl
  have hl1 : 1 ≤ l := by
    have : 0 ≤ C * B / A := by positivity
    linarith
  have hlpos : 0 < l := by linarith
  have key := hineq (fun x => φ (l⁻¹ * x))
    (hφd.comp (contDiff_const.mul contDiff_id))
    (by simpa using hφc.comp_smul (inv_ne_zero hlpos.ne'))
  have e1 : ∫ x, φ (l⁻¹ * x) ^ 2 = l * A := by
    have := Measure.integral_comp_mul_left (fun x => φ x ^ 2) l⁻¹
    simp only [inv_inv, abs_of_pos hlpos, smul_eq_mul] at this
    rw [this]
  have e2 : ∫ x, deriv (fun x => φ (l⁻¹ * x)) x ^ 2 = B / l := by
    have : ∀ x, deriv (fun x => φ (l⁻¹ * x)) x ^ 2 = l⁻¹ ^ 2 * (deriv φ (l⁻¹ * x)) ^ 2 := by
      intro x
      rw [deriv_comp_mul_left]; simp [mul_pow]
    simp_rw [this]
    rw [integral_const_mul]
    have := Measure.integral_comp_mul_left (fun x => deriv φ x ^ 2) l⁻¹
    simp only [inv_inv, abs_of_pos hlpos, smul_eq_mul] at this
    rw [this]; field_simp; rfl
  rw [e1, e2] at key
  have h3 : l * A * l ≤ (C - 1) * B := by
    have : l * A + B / l ≤ C * (B / l) := key
    have h4 : (l * A) * l + B ≤ C * B := by
      have := mul_le_mul_of_nonneg_right this hlpos.le
      field_simp at this
      linarith
    linarith
  have : (C - 1) * B < l * A * l := by
    have h5 : l * A ≥ A + C * B := by
      have : l * A = A + C * B := by rw [hl]; field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hl1 (mul_pos hlpos hA0).le]
  linarith
