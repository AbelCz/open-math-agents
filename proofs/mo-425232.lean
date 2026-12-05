import OMAStatements.S_mo_425232

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have h : HasDerivAt (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂) (c₁ * ((2-n-α) * r ^ (2-n-α-1))) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul c₁).add_const c₂
  rw [h.deriv]
  have : r ^ (n-1+α) * r ^ (2-n-α-1) = 1 := by
    rw [← Real.rpow_add hr]
    have : n - 1 + α + (2 - n - α - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc _ = c₁ * (2-n-α) * (r ^ (n-1+α) * r ^ (2-n-α-1)) := by ring
    _ = _ := by rw [this]; ring
