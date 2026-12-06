import OMAStatements.S_mo_429443

namespace OMA.S_mo_429443

lemma son56_top : (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace
    = (inferInstance : UniformSpace ℝ).toTopologicalSpace := by
  rw [UniformSpace.toTopologicalSpace_comap]
  exact (Real.isOpenEmbedding_exp.isInducing.eq_induced).symm

lemma son56_ne : UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ) ≠ (inferInstance : UniformSpace ℝ) := by
  intro h
  have huc : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)) inferInstance Real.exp :=
    uniformContinuous_comap
  rw [h] at huc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, H⟩ := huc 1 one_pos
  have h1 := @H (Real.log (4 / δ) + δ/2) (Real.log (4/δ)) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have hp : (0:ℝ) < 4 / δ := by positivity
  rw [Real.dist_eq, Real.exp_add, Real.exp_log hp, ← mul_sub_one, abs_of_nonneg (by
    have := Real.add_one_le_exp (δ/2)
    have : 0 ≤ Real.exp (δ/2) - 1 := by linarith
    positivity)] at h1
  have := Real.add_one_le_exp (δ/2)
  have h2 : 4 / δ * (δ / 2) ≤ 4 / δ * (Real.exp (δ/2) - 1) := by
    apply mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h3 : 4 / δ * (δ / 2) = 2 := by field_simp; ring
  linarith

end OMA.S_mo_429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  intro ordinary exponential
  exact ⟨OMA.S_mo_429443.son56_top, OMA.S_mo_429443.son56_ne⟩
