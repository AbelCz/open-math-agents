import OMAStatements.S_mo_239017

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have d1 : deriv (fun w : ℂ => w - 2*w^2) z = 1 - 4*z := by
    rw [deriv_fun_sub (by fun_prop) (by fun_prop)]
    simp; ring
  have d2 : deriv (fun w : ℂ => -Complex.I*(w+2*w^2)) z = -Complex.I*(1 + 4*z) := by
    rw [deriv_const_mul _ (by fun_prop), deriv_fun_add (by fun_prop) (by fun_prop)]
    simp; ring
  have d3 : deriv (fun w : ℂ => -2*Complex.I*w^3) z = -2*Complex.I*(3*z^2) := by
    rw [deriv_const_mul _ (by fun_prop)]
    simp
  rw [d1, d2, d3]
  refine ⟨?_, by norm_num⟩
  ring_nf
  simp [Complex.I_sq]
  ring
