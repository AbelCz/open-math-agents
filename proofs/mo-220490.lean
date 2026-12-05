import OMAStatements.S_mo_220490

-- Problem: Is the sum of spectral projections a projection?
-- Upstream: formal-conjectures statements/mo-220490.lean:0 (declaration OMA.S_mo_220490.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have h : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]; abel
  rw [h]
  constructor
  · intro h2; simpa using h2
  · intro h2; rw [h2, add_zero]
