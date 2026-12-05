import OMAStatements.S_mo_151747

-- Problem: Quadratic transformation of hypergeometric function 2F1
-- Upstream: formal-conjectures statements/mo-151747.lean:0 (declaration OMA.S_mo_151747.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x
  dsimp only
  obtain ⟨c, hc⟩ : ∃ c, c = b - 3/2 := ⟨_, rfl⟩
  have hb : b = c + 3/2 := by rw [hc]; ring
  rw [← hc]
  subst hb
  intro h0 h1 h2 h3
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_succ]
  simp only [add_zero, zero_add, one_mul, mul_one, pow_zero, pow_one]
  norm_num
  field_simp
  ring
