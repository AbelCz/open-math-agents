import OMAStatements.S_mo_239351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q h0 h1
  have hg : Summable (fun n : ℕ => q ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one h0 h1).mul_left q
    simpa [pow_succ, mul_comm] using this
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := fun n =>
    pow_le_pow_of_le_one h0 h1.le (by nlinarith)
  have hs : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _) hle hg
  refine ⟨hs, ?_⟩
  calc (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q ^ (n + 1) := hs.tsum_le_tsum hle hg
    _ = q / (1 - q) := by
      have : ∑' n : ℕ, q ^ (n + 1) = q * ∑' n : ℕ, q ^ n := by
        rw [← tsum_mul_left]; congr 1; ext n; ring
      rw [this, tsum_geometric_of_lt_one h0 h1]; ring
