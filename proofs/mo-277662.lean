import OMAStatements.S_mo_277662

open OMA.S_mo_277662 in
theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp0 hp1
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - p := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hpq : p = 1 - q := by rw [hq]; ring
  set r : ℝ := q ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; nlinarith
  have nr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have nq : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  -- summabilities and sums
  have sA : Summable (fun i : ℕ => r ^ i) := summable_geometric_of_lt_one hr0 hr1
  have sB : Summable (fun i : ℕ => (i : ℝ) * r ^ i) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 nr
  have sC : Summable (fun i : ℕ => q ^ i) := summable_geometric_of_lt_one hq0.le hq1
  have sD : Summable (fun i : ℕ => (i : ℝ) * q ^ i) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 nq
  have tA : ∑' i : ℕ, r ^ i = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have tB : ∑' i : ℕ, (i : ℝ) * r ^ i = r / (1 - r) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one nr
  have tC : ∑' i : ℕ, q ^ i = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0.le hq1
  have tD : ∑' i : ℕ, (i : ℝ) * q ^ i = q / (1 - q) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one nq
  have hlogq : ∀ i : ℕ, Real.log (q ^ i * p) = i * Real.log q + Real.log p := by
    intro i
    rw [Real.log_mul (by positivity) hp0.ne', Real.log_pow]
  -- diagonal
  have hdiag : ∀ i : ℕ, OMA.S_mo_277662.Pdiag p i * Real.log (OMA.S_mo_277662.Pdiag p i) =
      p ^ 2 * (2 * Real.log p) * r ^ i + p ^ 2 * (2 * Real.log q) * ((i : ℝ) * r ^ i) := by
    intro i
    unfold OMA.S_mo_277662.Pdiag
    rw [← hq, Real.log_pow, hlogq]
    simp only [hr]
    push_cast
    ring
  have Sdiag : ∑' i : ℕ, OMA.S_mo_277662.Pdiag p i * Real.log (OMA.S_mo_277662.Pdiag p i) =
      p ^ 2 * (2 * Real.log p) * (1 - r)⁻¹ + p ^ 2 * (2 * Real.log q) * (r / (1 - r) ^ 2) := by
    simp_rw [hdiag]
    rw [Summable.tsum_add (sA.mul_left _) (sB.mul_left _), tsum_mul_left, tsum_mul_left, tA, tB]
  -- off diagonal
  have hoff : ∀ x : ℕ × ℕ, OMA.S_mo_277662.Poff p x * Real.log (OMA.S_mo_277662.Poff p x) =
      (2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q)) * (r ^ x.1 * q ^ x.2) +
      (2 * p ^ 2 * q * (2 * Real.log q)) * (((x.1 : ℝ) * r ^ x.1) * q ^ x.2) +
      (2 * p ^ 2 * q * Real.log q) * (r ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
    intro x
    obtain ⟨i, d⟩ := x
    have hP : OMA.S_mo_277662.Poff p (i, d) = 2 * p ^ 2 * q * (r ^ i * q ^ d) := by
      unfold OMA.S_mo_277662.Poff
      rw [← hq]
      simp only [hr]
      ring
    have hpos : 0 < r ^ i * q ^ d := by positivity
    have hX : Real.log (r ^ i * q ^ d) = 2 * i * Real.log q + d * Real.log q := by
      rw [Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow, hr]
      push_cast
      ring
    have h2 : Real.log (2 * p ^ 2 * q) = Real.log 2 + 2 * Real.log p + Real.log q := by
      rw [Real.log_mul (by positivity) hq0.ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      push_cast
      ring
    rw [hP, Real.log_mul (by positivity) hpos.ne', h2, hX]
    simp only []
    ring
  have Soff : ∑' x : ℕ × ℕ, OMA.S_mo_277662.Poff p x * Real.log (OMA.S_mo_277662.Poff p x) =
      (2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q)) * ((1 - r)⁻¹ * (1 - q)⁻¹) +
      (2 * p ^ 2 * q * (2 * Real.log q)) * ((r / (1 - r) ^ 2) * (1 - q)⁻¹) +
      (2 * p ^ 2 * q * Real.log q) * ((1 - r)⁻¹ * (q / (1 - q) ^ 2)) := by
    have hsA := summable_norm_iff.mpr sA
    have hsB := summable_norm_iff.mpr sB
    have hsC := summable_norm_iff.mpr sC
    have hsD := summable_norm_iff.mpr sD
    have m1 := summable_mul_of_summable_norm hsA hsC
    have m2 := summable_mul_of_summable_norm hsB hsC
    have m3 := summable_mul_of_summable_norm hsA hsD
    simp_rw [hoff]
    rw [Summable.tsum_add ((m1.mul_left _).add (m2.mul_left _)) (m3.mul_left _),
      Summable.tsum_add (m1.mul_left _) (m2.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left]
    rw [← tsum_mul_tsum_of_summable_norm hsA hsC, ← tsum_mul_tsum_of_summable_norm hsB hsC,
      ← tsum_mul_tsum_of_summable_norm hsA hsD, tA, tB, tC, tD]
  unfold OMA.S_mo_277662.entropy2
  rw [Sdiag, Soff]
  have hp : p = 1 - q := hpq
  have h1q : 1 - q = p := by linarith
  have h1r : 1 - r = p * (1 + q) := by rw [hr]; nlinarith
  have hq' : 1 + q = 2 - p := by linarith
  rw [h1q, h1r, hq', ← hq]
  have : p ≠ 0 := hp0.ne'
  have h2p : (2 - p) ≠ 0 := by linarith
  have hqq : q = 1 - p := hq
  subst hqq
  simp only [hr]
  field_simp
  ring
