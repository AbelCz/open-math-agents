import OMAStatements.S_mo_313235
import Mathlib

open OMA.S_mo_313235 in
theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hp := Real.pi_pos
  have hL : 0 < L := by linarith
  refine ⟨?_, ?_⟩
  · have : Real.pi / L < 1 := by rw [div_lt_one hL]; exact h1
    have h0 : 0 ≤ Real.pi / L := by positivity
    nlinarith
  · intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 ≤ (n : ℝ) * Real.pi / L := by
      rw [le_div_iff₀ hL]; nlinarith
    nlinarith
