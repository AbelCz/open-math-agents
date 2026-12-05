import OMAStatements.S_mo_366570

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  have h : (fun t => OMA.S_mo_366570.jac b c t x y z) = fun t : ℝ =>
      (b x (b y z) + b y (b z x) + b z (b x y)) +
      t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)) +
      (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)) := by
    funext t
    simp only [OMA.S_mo_366570.jac, OMA.S_mo_366570.deform, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y))) (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y))
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y))) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).smul_const (c x (c y z) + c y (c z x) + c z (c x y))
  have := ((hasDerivAt_const (0:ℝ) (b x (b y z) + b y (b z x) + b z (b x y))).add h1).add h2
  exact this.congr_deriv (by simp)
