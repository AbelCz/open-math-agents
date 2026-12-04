import OMAStatements.S_mo_413328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x y
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp only [OMA.S_mo_413328.flow]
    linear_combination (x ^ 2 + y ^ 2) * h
  · intro x y
    constructor
    · simp [OMA.S_mo_413328.flow]
    · simp [OMA.S_mo_413328.flow]
  · have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have h2 := h1.sin
    have hf : (fun t => (OMA.S_mo_413328.flow t 1 0).2) = fun t : ℝ => Real.sin (2 * Real.pi * t) := by
      funext t
      simp [OMA.S_mo_413328.flow]
    rw [hf]
    convert h2 using 1
    simp
  · exact mul_ne_zero two_ne_zero Real.pi_ne_zero
