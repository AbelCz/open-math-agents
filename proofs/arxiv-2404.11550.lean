import OMAStatements.S_arxiv_2404_11550
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α h ε hε
  have hs := h (α + ε) (by linarith)
  have hpos : ∀ m : ℕ, 0 < ((m : ℝ) + 1) ^ (α + ε) :=
    fun m => Real.rpow_pos_of_pos (by positivity) _
  have hA : ∀ m : ℕ, ‖A m‖ = (‖A m‖ / ((m : ℝ) + 1) ^ (α + ε)) * ((m : ℝ) + 1) ^ (α + ε) := by
    intro m
    rw [div_mul_cancel₀ _ (hpos m).ne']
  have hnn : ∀ m : ℕ, 0 ≤ ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε) :=
    fun m => div_nonneg (norm_nonneg _) (hpos m).le
  constructor
  · rw [Asymptotics.isLittleO_iff_tendsto (by intro m hm; exact absurd hm (hpos m).ne')]
    exact hs.tendsto_atTop_zero
  · apply Asymptotics.IsBigO.of_bound (∑' m : ℕ, ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε))
    filter_upwards with N
    have hMnn : 0 ≤ ((N : ℝ) + 1) ^ max 0 (α + ε) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun m _ => norm_nonneg _)),
      Real.norm_of_nonneg hMnn]
    have key : ∀ m ∈ Finset.range N,
        ((m : ℝ) + 1) ^ (α + ε) ≤ ((N : ℝ) + 1) ^ max 0 (α + ε) := by
      intro m hm
      have hmN : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have := Finset.mem_range.1 hm
        have : (m : ℝ) ≤ N := by exact_mod_cast this.le
        linarith
      by_cases hβ : 0 ≤ α + ε
      · rw [max_eq_right hβ]
        exact Real.rpow_le_rpow (by positivity) hmN hβ
      · rw [max_eq_left (le_of_not_ge hβ), Real.rpow_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (le_of_not_ge hβ)
    calc ∑ m ∈ Finset.range N, ‖A m‖
        ≤ ∑ m ∈ Finset.range N,
            (‖A m‖ / ((m : ℝ) + 1) ^ (α + ε)) * ((N : ℝ) + 1) ^ max 0 (α + ε) := by
          apply Finset.sum_le_sum
          intro m hm
          conv_lhs => rw [hA m]
          exact mul_le_mul_of_nonneg_left (key m hm) (hnn m)
      _ = (∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε)) *
            ((N : ℝ) + 1) ^ max 0 (α + ε) := by rw [Finset.sum_mul]
      _ ≤ (∑' m : ℕ, ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε)) * ((N : ℝ) + 1) ^ max 0 (α + ε) :=
          mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun m _ => hnn m)) hMnn
