import OMAStatements.S_arxiv_2103_11947

-- Problem: Zeros of Gaussian power series, Hardy spaces and determinantal point processes
-- Upstream: formal-conjectures statements/arxiv-2103.11947.lean:0 (declaration OMA.S_arxiv_2103_11947.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2103_11947 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  set φ : ℝ := 2 * Real.pi * θ with hφ
  set w : ℂ := (q : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) with hw
  set w' : ℂ := (q : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) with hw'
  have hnw : ‖w‖ < 1 := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
    simpa using hq
  have hnw' : ‖w'‖ < 1 := by
    rw [hw', norm_mul, show -(φ:ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
    simpa using hq
  have hpos : ∀ n : ℕ, spectralTerm q θ (n : ℤ) = w ^ n := by
    intro n
    simp only [spectralTerm, Int.natAbs_natCast, hw, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    simp only [hφ]; push_cast; ring
  have hneg : ∀ n : ℕ, spectralTerm q θ (-((n : ℤ) + 1)) = w' ^ (n + 1) := by
    intro n
    simp only [spectralTerm, hw', mul_pow, ← Complex.exp_nat_mul]
    have : (-((n:ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]
    congr 2
    simp only [hφ]; push_cast; ring
  have hs1 : HasSum (fun n : ℕ => spectralTerm q θ (n : ℤ)) (1 - w)⁻¹ := by
    simp only [hpos]; exact hasSum_geometric_of_norm_lt_one hnw
  have hs2 : HasSum (fun n : ℕ => spectralTerm q θ (-((n : ℤ) + 1))) (w' / (1 - w')) := by
    simp only [hneg, pow_succ]
    have := (hasSum_geometric_of_norm_lt_one hnw').mul_right w'
    simpa [div_eq_inv_mul, mul_comm] using this
  rw [tsum_of_nat_of_neg_add_one hs1.summable hs2.summable, hs1.tsum_eq, hs2.tsum_eq]
  have h1 : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := by linear_combination -h
    rw [this] at hnw; simp at hnw
  have h2 : 1 - w' ≠ 0 := by
    intro h
    have : w' = 1 := by linear_combination -h
    rw [this] at hnw'; simp at hnw'
  have hww : w * w' = (q:ℂ) ^ 2 := by
    rw [hw, hw']
    have : Complex.exp ((φ:ℂ) * Complex.I) * Complex.exp (-(φ:ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc _ = (q:ℂ)^2 * (Complex.exp ((φ:ℂ) * Complex.I) * Complex.exp (-(φ:ℂ) * Complex.I)) := by ring
      _ = _ := by rw [this]; ring
  have hws : w + w' = 2 * (q:ℂ) * (Real.cos φ : ℂ) := by
    rw [hw, hw']
    have e1 := Complex.exp_mul_I (φ:ℂ)
    have e2 := Complex.exp_mul_I (-(φ:ℂ))
    rw [e1, e2, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hden : 1 - 2 * (q:ℂ) * (Real.cos φ : ℂ) + (q:ℂ) ^ 2 = (1 - w) * (1 - w') := by
    rw [← hws, ← hww]; ring
  rw [hden, ← hww]
  field_simp
  ring
