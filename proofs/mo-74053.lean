import OMAStatements.S_mo_74053

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  have h1 : ∀ x y : Fin 4 → ℝ, 0 ≤ D x y := by
    intro x y; unfold D; positivity
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro x y; unfold D; simp only [dist_comm (x _)]
  · intro x y
    constructor
    · intro h
      unfold D at h
      have a0 := dist_nonneg (x := x 0) (y := y 0)
      have a1 := dist_nonneg (x := x 1) (y := y 1)
      have a2 := dist_nonneg (x := x 2) (y := y 2)
      have a3 := dist_nonneg (x := x 3) (y := y 3)
      have e0 : dist (x 0) (y 0) = 0 := by linarith
      have e1 : dist (x 1) (y 1) = 0 := by linarith
      have e2 : dist (x 2) (y 2) = 0 := by linarith
      have e3 : dist (x 3) (y 3) = 0 := by linarith
      funext i
      fin_cases i
      · exact dist_eq_zero.1 e0
      · exact dist_eq_zero.1 e1
      · exact dist_eq_zero.1 e2
      · exact dist_eq_zero.1 e3
    · rintro rfl; simp [D]
  · intro x y z
    unfold D
    have := dist_triangle (x 0) (y 0) (z 0)
    have := dist_triangle (x 1) (y 1) (z 1)
    have := dist_triangle (x 2) (y 2) (z 2)
    have := dist_triangle (x 3) (y 3) (z 3)
    linarith
