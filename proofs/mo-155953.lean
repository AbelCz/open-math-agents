import OMAStatements.S_mo_155953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun n hn => by omega⟩
  · have h : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m)
        = fun m : ℕ => (Real.sqrt m)⁻¹ := by
      funext m
      push_cast
      rw [add_sub_cancel_left, one_div]
    rw [h]
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
