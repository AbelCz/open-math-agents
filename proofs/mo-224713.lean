import OMAStatements.S_mo_224713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  set q : ℝ := Real.exp (-a) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hqn : ∀ n : ℕ, Real.exp (-a * n) = q ^ n := by
    intro n
    rw [hq, ← Real.exp_nat_mul]; ring_nf
  set f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) with hf
  have hnorm : ∀ n : ℕ, ‖f n‖ ≤ q ^ n := by
    intro n
    simp only [hf]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hqn]
    have h1 : ‖((n : ℂ) + 1) ^ (-s)‖ = ((n : ℝ) + 1) ^ (-s.re) := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [h1]
    have h2 : ((n : ℝ) + 1) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by linarith)
    calc q ^ n * ((n : ℝ) + 1) ^ (-s.re) ≤ q ^ n * 1 := by
          apply mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0.le n)
      _ = q ^ n := mul_one _
  have hsum : Summable f :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hq0.le hq1) hnorm
  have hbound : ‖(∑' n : ℕ, f n) - 1‖ ≤ q / (1 - q) := by
    have h0 : f 0 = 1 := by simp [hf]
    rw [hsum.tsum_eq_zero_add, h0, add_sub_cancel_left]
    have hs1 : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
    calc ‖∑' n : ℕ, f (n + 1)‖ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' n : ℕ, q ^ (n + 1) := by
          apply Summable.tsum_le_tsum (fun n => hnorm (n + 1)) hs1.norm
          exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0.le hq1)
      _ = q / (1 - q) := by
          have : ∀ n : ℕ, q ^ (n + 1) = q * q ^ n := fun n => by ring
          simp_rw [this]
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
          field_simp
  refine ⟨hsum, hbound, fun hlog => ?_⟩
  have hq2 : q < 1 / 2 := by
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hq, ← h2]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hlt : q / (1 - q) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hbound
  linarith
