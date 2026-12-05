import OMAStatements.S_mo_413328
import Mathlib

open OMA.S_mo_413328

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, by positivity⟩
  · intro t x y
    simp only [flow]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
  · intro x y
    refine ⟨by simp [flow], ?_⟩
    have h1 : Real.cos (2 * Real.pi * 1) = 1 := by simp
    have h2 : Real.sin (2 * Real.pi * 1) = 0 := by simp
    simp [flow, h1, h2]
  · have h := (((hasDerivAt_id (0:ℝ)).const_mul (2 * Real.pi)).sin)
    simp only [id, mul_one, mul_zero, Real.cos_zero, one_mul] at h
    simpa [flow] using h
