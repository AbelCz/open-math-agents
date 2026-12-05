import OMAStatements.S_mo_429175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  let x : Fin 3 → ℚ := ![1, 0, 0]
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [x] at this
  have hsum : ∀ u v : ℤ, (∑ i : Fin 3, ∑ j : Fin 3,
      x i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) * x j) =
        (u : ℚ) * (A 0 0 : ℚ) - (v : ℚ) * (B 0 0 : ℚ) := by
    intro u v
    simp [x, Fin.sum_univ_succ]
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, x, hx, ?_⟩
    rw [hsum, h.1]; simp
  · refine ⟨B 0 0, A 0 0, ?_, x, hx, ?_⟩
    · by_contra h2
      push Not at h2
      exact h ⟨h2.2, h2.1⟩
    · rw [hsum]; ring
