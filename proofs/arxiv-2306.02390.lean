import OMAStatements.S_arxiv_2306_02390

-- Problem: The $(2,3)$-generation of the finite simple odd-dimensional orthogonal groups
-- Upstream: formal-conjectures statements/arxiv-2306.02390.lean:0 (declaration OMA.S_arxiv_2306_02390.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2306_02390

set_option maxHeartbeats 4000000 in
theorem son16_t1 (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) : xbar F a ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, xbar] <;> field_simp <;> simp

set_option maxHeartbeats 4000000 in
theorem son16_t2 (F : Type) [Field F] (h2 : (2:F) ≠ 0) : ybar F ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar] <;> field_simp <;> ring_nf <;> norm_num <;> field_simp

set_option maxHeartbeats 4000000 in
theorem son16_t3 (F : Type) [Field F] (h2 : (2:F) ≠ 0) : (ybar F).det = 1 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, ybar, Fin.succAbove]
  rw [show (2:F) * (-1/2) = -1 by field_simp]
  norm_num

set_option maxHeartbeats 4000000 in
theorem son16_t4 (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, xbar, J] <;> field_simp <;> simp

set_option maxHeartbeats 4000000 in
theorem son16_t5 (F : Type) [Field F] (h2 : (2:F) ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, ybar, J] <;> field_simp <;> ring_nf <;> simp

set_option maxHeartbeats 4000000 in
theorem son16_t6 (F : Type) [Field F] (h2 : (2:F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [Matrix.trace, Fin.sum_univ_succ, xbar, ybar]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  exact ⟨son16_t1 F h2 a ha, son16_t2 F h2, son16_t3 F h2, son16_t4 F h2 a ha, son16_t5 F h2, son16_t6 F h2 a ha⟩
