import OMAStatements.S_mo_355256

-- Problem: First Dirichlet eigenvalue below second Neumann eigenvalue?
-- Upstream: formal-conjectures statements/mo-355256.lean:0 (declaration OMA.S_mo_355256.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hk : k * L = Real.pi := by simp only [k]; field_simp
  have du : deriv u = fun x => k * Real.cos (k * x) := by
    funext x
    have : HasDerivAt u (Real.cos (k * x) * (k * 1)) x :=
      ((hasDerivAt_id x).const_mul k).sin
    rw [this.deriv]; ring
  have dv : deriv v = fun x => -(k * Real.sin (k * x)) := by
    funext x
    have : HasDerivAt v (-Real.sin (k * x) * (k * 1)) x :=
      ((hasDerivAt_id x).const_mul k).cos
    rw [this.deriv]; ring
  have ddu : deriv (deriv u) = fun x => -(k ^ 2) * u x := by
    rw [du]; funext x
    have : HasDerivAt (fun x => k * Real.cos (k * x)) (k * (-Real.sin (k * x) * (k * 1))) x :=
      (((hasDerivAt_id x).const_mul k).cos).const_mul k
    rw [this.deriv]; simp only [u]; ring
  have ddv : deriv (deriv v) = fun x => -(k ^ 2) * v x := by
    rw [dv]; funext x
    have : HasDerivAt (fun x => -(k * Real.sin (k * x))) (-(k * (Real.cos (k * x) * (k * 1)))) x :=
      ((((hasDerivAt_id x).const_mul k).sin).const_mul k).neg
    rw [this.deriv]; simp only [v]; ring
  refine ⟨by simp [u], by simp [u, hk], ?_, by simp [dv], by simp [dv, hk], by simp [v],
    fun x => by rw [ddu], fun x => by rw [ddv]⟩
  have : k * (L / 2) = Real.pi / 2 := by rw [← mul_div_assoc, hk]
  simp [u, this]

