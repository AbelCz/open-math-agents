import OMAStatements.S_mo_348073
import Mathlib

-- Problem: The log transform turns scalar multiplication into addition. Is there an analogous
-- transformation for matrix-vector multiplication?
-- Upstream: formal-conjectures statements/mo-348073.lean:0 (declaration OMA.S_mo_348073.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- The shear [[1,1],[0,1]] fixes e1, forcing its offset c = 0, but moves e2: contradiction
-- with injectivity.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _
  rintro ⟨f, hinj, h⟩
  obtain ⟨c, hc⟩ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have e1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] = ![1, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have n1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 0; simp at this
  have n2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 1; simp at this
  have h1 := hc ![1, 0] n1
  rw [e1] at h1
  have hc0 : c = 0 := by
    have : f ![1, 0] + 0 = f ![1, 0] + c := by rw [add_zero]; exact h1
    exact (add_left_cancel this).symm
  have h2 := hc ![0, 1] n2
  rw [e2, hc0, add_zero] at h2
  have := congrFun (hinj h2) 0
  simp at this
