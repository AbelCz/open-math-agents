import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  by_contra hf
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hf (LinearMap.ext hne)
  have hb := h Set.univ
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hb
  obtain ⟨r, hr⟩ := hb
  have hm : f (((|r| + 1) / f v) • v) ∈ f '' Set.univ := ⟨_, Set.mem_univ _, rfl⟩
  have h2 := hr hm
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Metric.mem_closedBall, dist_zero_right,
    Real.norm_eq_abs] at h2
  have h3 : |(|r| + 1)| = |r| + 1 := abs_of_nonneg (by positivity)
  rw [h3] at h2
  linarith [le_abs_self r]
