import OMAStatements.S_mo_410392
import Mathlib.Analysis.Real.Pi.Bounds

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0,0),(1,0),(0,1),(1,1)], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp
  · intro k l hkl
    have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> norm_num <;> first | exact h2 | skip
  · have hp := Real.pi_gt_three
    have : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) < 2 := by
      rw [Int.floor_lt]
      rw [div_lt_iff₀ (by positivity)]
      push_cast; nlinarith
    omega
