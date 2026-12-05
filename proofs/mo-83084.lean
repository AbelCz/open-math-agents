import OMAStatements.S_mo_83084

-- Problem: Intrinsic measure on symmetric semi positive definite matrices?
-- Upstream: formal-conjectures statements/mo-83084.lean:0 (declaration OMA.S_mo_83084.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hb
  have hsq : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have hpos : 0 < Real.sqrt a * Real.sqrt c := by positivity
  have h1 : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [div_pow, hsq, div_le_one (by positivity)]
    exact hb
  refine ⟨?_, by linarith⟩
  have := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : b / (Real.sqrt a * Real.sqrt c) * (b / (Real.sqrt a * Real.sqrt c)) ≤ 1)
  exact this
