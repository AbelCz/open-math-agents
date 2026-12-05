import OMAStatements.S_mo_302806

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  have h := Real.cosh_sq t
  have h2 := Real.sinh_sq t
  refine ⟨?_, ?_, ?_⟩
  · have : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := by linarith
    linear_combination (x^2 - y^2) * this
  · rw [Real.cosh_add, Real.sinh_add]; ring
  · rw [Real.cosh_add, Real.sinh_add]; ring
