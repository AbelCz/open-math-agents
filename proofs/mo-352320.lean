import OMAStatements.S_mo_352320

open Polynomial OMA.S_mo_352320

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  refine ⟨by simp [fiber], fun s hs => ?_⟩
  rw [Ideal.eq_top_iff_one]
  have h1 : (X : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
  have h2 : (X + C s : ℚ[X]) ∈ fiber s := Ideal.subset_span (by simp)
  have h3 : (C s : ℚ[X]) ∈ fiber s := by
    have := (fiber s).sub_mem h2 h1
    simpa using this
  have h4 := (fiber s).mul_mem_left (C s⁻¹) h3
  rw [← C_mul, inv_mul_cancel₀ hs, C_1] at h4
  exact h4
