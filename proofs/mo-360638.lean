import OMAStatements.S_mo_360638
import Mathlib

open OMA.S_mo_360638 in
theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hstep : ∀ y : ℝ, |step a y| ≤ a * |y| := by
    intro y
    unfold step
    split_ifs with h
    · simp; positivity
    · rw [abs_mul, abs_of_pos ha]
  have hb : ∀ n, |orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      show |step a (orbit a x n)| ≤ _
      calc |step a (orbit a x n)| ≤ a * |orbit a x n| := hstep _
        _ ≤ a * (a ^ n * |x|) := by gcongr
        _ = a ^ (n + 1) * |x| := by ring
  refine ⟨hb, ?_⟩
  have h0 : Filter.Tendsto (fun n : ℕ => a ^ n * |x|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
  exact squeeze_zero_norm (fun n => by simpa using hb n) h0
