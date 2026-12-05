import OMAStatements.S_mo_280601

open OMA.S_mo_280601

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs h3
  have hne : s ≠ 0 := hs.ne'
  have key : s⁻¹ * s⁻¹ = 1/3 := by
    rw [← h3]; field_simp
  constructor
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [p, Fin.sum_univ_three, neg_div, div_eq_mul_inv] <;> nlinarith [key]
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact absurd rfl h
      | (simp [p, Fin.sum_univ_three, neg_div, div_eq_mul_inv]; nlinarith [key])
