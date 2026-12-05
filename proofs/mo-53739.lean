import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hne : x + c ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
  constructor
  · exact (h1.fun_inv hne).congr_deriv (by field_simp)
  · have h2 : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (2 * (x + c)) x := by
      simpa using h1.fun_pow 2
    have h3 := (h2.fun_inv (pow_ne_zero 2 hne)).neg
    exact h3.congr_deriv (by field_simp)
