import OMAStatements.S_mo_190770

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have h3 : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by decide
  refine ⟨fun g h h2 => ?_, fun σ => ⟨?_, ?_⟩⟩
  · have := orderOf_dvd_of_pow_eq_one (h3 g h)
    rw [h2] at this
    omega
  · rintro ⟨g, h, rfl⟩
    simp only [map_mul, map_inv, mul_inv_rev]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with a | a <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign h) with b | b <;> simp [a, b]
  · have : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → ∃ g h : Equiv.Perm (Fin 3), σ = g * h * g⁻¹ * h⁻¹ := by
      decide
    exact this σ
