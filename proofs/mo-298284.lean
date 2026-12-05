import OMAStatements.S_mo_298284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  have hp : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0:ℝ) * Real.log c) 0 := by
    have := (hasDerivAt_id (0:ℝ)).const_rpow hc
    simpa using this
  refine ⟨?_, fun hc1 h0 => ?_⟩
  · have := hf.mul hp
    simp only [Real.rpow_zero, one_mul, mul_one] at this
    exact this
  · intro h
    have hl : Real.log c ≠ 0 := by
      intro h'
      rcases Real.log_eq_zero.mp h' with h1 | h1 | h1 <;> first | linarith | exact hc1 h1
    have : f 0 * Real.log c = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h0 h1
    · exact hl h1
