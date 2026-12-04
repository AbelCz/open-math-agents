import OMAStatements.S_mo_419667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_one] at h1
  rw [s4] at h4
  have hu : u ^ 2 = 0 := by
    have e1 : v + u ^ 2 + 1 = 0 := by simpa using h1
    have e2 : v + u ^ 2 / 8 + 1 = 0 := by
      have : (4 : ℝ) * 2 = 8 := by norm_num
      rw [this] at h4
      exact h4
    linarith
  have hu0 : u = 0 := by simpa using hu
  refine ⟨hu0, ?_⟩
  rw [hu0] at h1
  simp at h1
  linarith
