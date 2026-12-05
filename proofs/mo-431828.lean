import OMAStatements.S_mo_431828

open OMA.S_mo_431828

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := lt_of_lt_of_le hε hεκ
  have hd : 0 < 1 + t * κ := by positivity
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add 1
    have h2 := (hasDerivAt_const t κ).fun_div h1 hd.ne'
    unfold parallel
    refine h2.congr_deriv ?_
    field_simp
    ring
  · unfold parallel
    have : (t + 1 / ε)⁻¹ = ε / (1 + t * ε) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) hd]
    nlinarith
