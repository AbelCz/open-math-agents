import OMAStatements.S_mo_155506

open OMA.S_mo_155506

theorem son56_ne : (y₁ * s₁ : Equiv.Perm ℤ) ≠ s₁ * y₁ := by
  intro h
  have := congrArg (fun f : Equiv.Perm ℤ => f 0) h
  simp [Equiv.Perm.mul_apply, y₁, s₁] at this

theorem son56_comm : (y₁ * y₂ : Equiv.Perm ℤ) = y₂ * y₁ := by
  ext m
  simp only [Equiv.Perm.mul_apply, y₁, y₂, Equiv.coe_fn_mk]
  split_ifs <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  unfold x₁ x₂ at h
  rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, son56_comm] at h
  have h2 := add_left_cancel h
  have h3 := MonoidAlgebra.of_injective h2
  exact son56_ne h3
