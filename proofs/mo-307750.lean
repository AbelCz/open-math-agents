import OMAStatements.S_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  refine ⟨by ring, ?_, by simp⟩
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have : HasDerivAt (fun x : ℝ => (x + y - 1) ^ 2) (2 * (x + y - 1)) x := by
      have h := ((hasDerivAt_id' x).add_const y).sub_const 1
      have := h.fun_pow 2
      simpa using this
    exact this.deriv
  rw [h1]
  have : HasDerivAt (fun x : ℝ => 2 * (x + y - 1)) 2 (1 - y) := by
    have := ((((hasDerivAt_id' (1 - y)).add_const y).sub_const 1).const_mul 2)
    simpa using this
  exact this.deriv
