import OMAStatements.S_mo_429258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have h1 := h 1 ?_
  · exact h1 ⟨1, by simp⟩
  intro n
  have hN : 0 < n.factorial := Nat.factorial_pos n
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le Real.pi hN
  have hNr : (0 : ℝ) < n.factorial := by exact_mod_cast hN
  have hlt : (1 : ℝ) / ((n.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) :=
    one_div_lt_one_div_of_lt hNr (by linarith)
  have hne : (k : ℝ) * Real.pi - j ≠ 0 :=
    ((irrational_pi.intCast_mul (ne_of_gt hk)).sub_intCast j).ne_zero
  have habs := abs_le.mp hjk
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-k, j, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith [habs.1]
  · refine ⟨k, -j, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith [habs.2]
