import OMAStatements.S_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have key : ∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) -
      ((1-t) • B + t • D) * ((1-t) • A + t • C) =
      (t * (1 - t)) • (A * D + C * B - B * C - D * A) := by
    intro t
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← hAB, ← hCD]
    module
  constructor
  · intro h
    have h2 := key (1/2)
    rw [h (1/2), sub_self] at h2
    have h3 : (1/2 * (1 - 1/2) : ℝ) ≠ 0 := by norm_num
    have := (smul_eq_zero.mp h2.symm).resolve_left h3
    have h4 : A * D + C * B - (B * C + D * A) = 0 := by rw [← this]; abel
    exact sub_eq_zero.mp h4
  · intro h t
    have h2 := key t
    have : A * D + C * B - B * C - D * A = 0 := by
      rw [sub_sub, sub_eq_zero]; exact h
    rw [this, smul_zero] at h2
    exact sub_eq_zero.mp h2
