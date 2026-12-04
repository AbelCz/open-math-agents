import OMAStatements.S_mo_260502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have hn : ∀ (x : ℝ) (n : ℤ),
      ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = ‖c n‖ := by
    intro x n
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hb : ∀ x : ℝ,
      ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hs : Summable (fun n : ℤ =>
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [hn x] using hc
    have h1 := norm_tsum_le_tsum_norm hs
    simpa only [hn x] using h1
  refine ⟨hb, fun f hf => ?_⟩
  filter_upwards [hf] with x hx
  rw [hx]
  exact hb x
