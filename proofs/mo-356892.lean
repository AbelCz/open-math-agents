import OMAStatements.S_mo_356892
import Mathlib

open Filter Set OMA.S_mo_356892
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hf : ∀ b, 0 < factor b ∧ factor b ≤ 1 / 2 := by
    intro b; cases b <;> simp [factor] <;> norm_num
  have hb : ∀ n, 0 ≤ run choose r n ∧ run choose r n ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [run]; exact hr.1
    | succ n ih =>
      obtain ⟨h0, h1⟩ := ih
      obtain ⟨f0, f1⟩ := hf (choose n)
      simp only [run]
      refine ⟨mul_nonneg f0.le h0, ?_⟩
      calc factor (choose n) * run choose r n ≤ (1 / 2) * (r * (1 / 2) ^ n) :=
            mul_le_mul f1 h1 h0 (by norm_num)
        _ = r * (1 / 2) ^ (n + 1) := by ring
  refine ⟨fun n => ⟨(hb n).1, ?_⟩, ?_, ?_⟩
  · calc run choose r n ≤ r * (1 / 2) ^ n := (hb n).2
      _ ≤ 1 * 1 := by
        apply mul_le_mul hr.2 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  · have h2 : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
    exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2) h2
  · intro hr0 n
    induction n with
    | zero => simpa [run] using hr0
    | succ n ih =>
      simp only [run]
      exact mul_pos (hf _).1 ih
