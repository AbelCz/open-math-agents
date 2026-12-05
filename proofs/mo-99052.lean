import OMAStatements.S_mo_99052

-- Problem: Image under "square-morphism"
-- Upstream: formal-conjectures statements/mo-99052.lean:0 (declaration OMA.S_mo_99052.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) (by norm_num)
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) (by norm_num)
    have h2 : (Z - x ^ 2 - y ^ 2 - 2 * x * y) * (Z - x ^ 2 - y ^ 2 + 2 * x * y) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ⟨x, y, -(x + y), by ring, rfl, rfl, by linear_combination (-1 : ℂ) * h3⟩
    · exact ⟨x, -y, -(x + -y), by ring, rfl, by ring, by linear_combination (-1 : ℂ) * h3⟩
