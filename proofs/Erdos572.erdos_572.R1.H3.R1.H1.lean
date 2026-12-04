import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1

-- Step Erdos572.erdos_572.R1.H3.R1.H1: hypothesis H1 of reduction Erdos572.erdos_572.R1.H3.R1
-- Credit: @AbelCz
-- H1 := (∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →     n ^ (k + 1) ≤ C * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))) ^ k) →   (     ∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,       c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤         (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℝ)   )

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R1_H3_R1.H1 := by
  intro h k hk
  obtain ⟨C, N, hC, hN⟩ := h k hk
  have hk1 : k ≠ 0 := by rcases hk with rfl | h6 <;> omega
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk1
  have hCr : (0:ℝ) < C := by exact_mod_cast hC
  refine ⟨((C:ℝ)⁻¹) ^ (1 / (k:ℝ)), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have h1 := hN n hn
  have h1r : (n:ℝ) ^ (k+1) ≤ C * ((SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℕ) : ℝ) ^ k := by exact_mod_cast h1
  set E : ℝ := ((SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) : ℕ) : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hn0 : (0:ℝ) ≤ n := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) hE0 hk1]
  rw [mul_pow, ← Real.rpow_natCast ((n:ℝ) ^ (1 + 1 / (k:ℝ))), ← Real.rpow_mul hn0,
    ← Real.rpow_natCast (((C:ℝ)⁻¹) ^ (1 / (k:ℝ))), ← Real.rpow_mul (by positivity)]
  have e1 : (1 + 1 / (k:ℝ)) * (k:ℝ) = (k:ℝ) + 1 := by field_simp
  have e2 : 1 / (k:ℝ) * (k:ℝ) = 1 := by field_simp
  rw [e1, e2, Real.rpow_one, show (k:ℝ) + 1 = ((k+1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [inv_mul_le_iff₀ hCr]
  linarith

