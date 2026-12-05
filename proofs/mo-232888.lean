import OMAStatements.S_mo_232888

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have h : (fun ε : ℝ => (u x + ε * v x) * deriv (fun y => u y + ε * v y) x)
      = fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x) := by
    funext ε
    have : HasDerivAt (fun y => u y + ε * v y) (deriv u x + ε * deriv v x) x :=
      hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)
    rw [this.deriv]
  rw [h]
  have h1 : HasDerivAt (fun ε : ℝ => u x + ε * v x) (v x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v x)).const_add (u x)
  have h2 : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (deriv v x) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (deriv v x)).const_add (deriv u x)
  have h3 := h1.mul h2
  have h4 : deriv (fun ε : ℝ => (u x + ε * v x) * (deriv u x + ε * deriv v x)) 0 = _ := h3.deriv
  rw [h4]
  simp
  ring
