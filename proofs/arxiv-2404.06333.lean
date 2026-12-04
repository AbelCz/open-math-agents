import OMAStatements.S_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ
  intro ι C
  have hC : ∀ x, C x = ι (PowerSeries.C x) := fun x => rfl
  have h1 : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    have e : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = Δ ^ ((1 : ℤ) + (-16) + 15) := by
      rw [zpow_add₀ hΔ, zpow_add₀ hΔ, zpow_one]
    rw [e]
    norm_num
  have h2 : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ) =
      ι (PowerSeries.C (1 / 2) * PowerSeries.C (k : ℚ) *
        (PowerSeries.C (1 / 12) + PowerSeries.X * a) * PowerSeries.C 8) := by
    simp only [hC, map_mul]
    generalize Δ ^ (-16 : ℤ) = u at h1 ⊢
    generalize Δ ^ (15 : ℤ) = v at h1 ⊢
    linear_combination (ι (PowerSeries.C (1 / 2)) * ι (PowerSeries.C (k : ℚ)) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * ι (PowerSeries.C 8)) * h1
  rw [h2]
  have h3 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := ℚ)
    (PowerSeries.C (1 / 2) * PowerSeries.C (k : ℚ) *
        (PowerSeries.C (1 / 12) + PowerSeries.X * a) * PowerSeries.C 8) 0
  simp only [Nat.cast_zero] at h3
  rw [h3]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, RingHom.coe_coe, map_mul, map_add,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, add_zero]
  ring
