import OMAStatements.S_mo_313306

-- Problem: Order relation between cohomology groups
-- Upstream: formal-conjectures statements/mo-313306.lean:0 (declaration OMA.S_mo_313306.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

lemma axis_rank : Module.finrank ℚ (OMA.S_mo_313306.axis) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℚ ℚ ℚ)
  have hr : LinearMap.range (LinearMap.snd ℚ ℚ ℚ) = ⊤ := LinearMap.range_eq_top.2 (fun y => ⟨(0, y), rfl⟩)
  rw [hr, finrank_top] at h
  have h2 : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
  rw [h2, Module.finrank_self] at h
  change Module.finrank ℚ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) = 1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    LinearMap.prod (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)
      (LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ)
  have hr : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro p
    refine ⟨(2 * p.1 - p.2, p.2 - p.1), ?_⟩
    ext <;> simp [d] <;> ring
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d]
  · simp [d]
  · simp [d]
  · simp [d]
  · rw [hr, top_inf_eq]
    rw [axis_rank]; norm_num
  · rw [hr]
    rw [axis_rank]
    have : Subsingleton (OMA.S_mo_313306.Plane ⧸ (⊤ : Submodule ℚ OMA.S_mo_313306.Plane)) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    rw [Module.finrank_zero_of_subsingleton]
    norm_num
