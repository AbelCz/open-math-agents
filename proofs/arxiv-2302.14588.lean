import OMAStatements.S_arxiv_2302_14588

-- Problem: Fractional Korn's inequalities without boundary conditions
-- Upstream: formal-conjectures statements/arxiv-2302.14588.lean:0 (declaration OMA.S_arxiv_2302_14588.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2302_14588 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  have hM0 : (0:ℝ) ≤ M := M.2
  set K : ℝ := 1 + 2 * (2 * lam + 3) ^ 2 + 2 * (2 * lam + 1) ^ 2 * (M:ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK0, ?_⟩
  intro n f hf x y a b hxa hyb
  have hlip : f x - f y ≤ (M:ℝ) * dist x y := by
    have := hf.dist_le_mul x y
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this
  set d := dist x y with hd
  have hd0 : 0 ≤ d := dist_nonneg
  set h := (a - f x) / lam with hh
  have hh0 : 0 < h := div_pos (by linarith) hlam
  have ha : a = f x + lam * h := by rw [hh]; field_simp; ring
  have ha' : f x + (f x - a) / lam = f x - h := by rw [hh]; ring
  rw [ha']
  set t := b - f x with ht
  have htb : b = f x + t := by rw [ht]; ring
  have htl : -((M:ℝ) * d) < t := by linarith
  unfold separation
  rw [← hd]
  have key : |lam * h - t| ≤ (2 * lam + 3) * |h + t| + (2 * lam + 1) * ((M:ℝ) * d) := by
    by_cases hc : -h / 2 ≤ t
    · have hu : 0 < h + t := by linarith
      rw [abs_of_pos hu]
      have : |lam * h - t| ≤ lam * h + |t| := by
        calc |lam * h - t| ≤ |lam * h| + |t| := abs_sub _ _
          _ = lam * h + |t| := by rw [abs_of_pos (by positivity)]
      have h2 : |t| ≤ h + t + h := by
        rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith
      nlinarith [mul_nonneg hM0 hd0, hlam]
    · push_neg at hc
      have hh2 : h < 2 * ((M:ℝ) * d) := by linarith
      have : |lam * h - t| ≤ lam * h + |t| := by
        calc |lam * h - t| ≤ |lam * h| + |t| := abs_sub _ _
          _ = lam * h + |t| := by rw [abs_of_pos (by positivity)]
      have ht2 : |t| ≤ (M:ℝ) * d := by
        rw [abs_of_neg (by linarith)]; linarith
      nlinarith [abs_nonneg (h + t), mul_nonneg hM0 hd0]
  have hsq : (lam * h - t) ^ 2 ≤ 2 * (2 * lam + 3) ^ 2 * (h + t) ^ 2 + 2 * (2 * lam + 1) ^ 2 * ((M:ℝ) ^ 2 * d ^ 2) := by
    have := sq_le_sq' (by linarith [abs_nonneg (lam * h - t), neg_abs_le (lam * h - t)] : -((2 * lam + 3) * |h + t| + (2 * lam + 1) * ((M:ℝ) * d)) ≤ lam * h - t) (le_trans (le_abs_self _) key)
    have e1 : ((2 * lam + 3) * |h + t| + (2 * lam + 1) * ((M:ℝ) * d)) ^ 2 ≤
        2 * ((2 * lam + 3) * |h + t|) ^ 2 + 2 * ((2 * lam + 1) * ((M:ℝ) * d)) ^ 2 := by
      nlinarith [sq_nonneg ((2 * lam + 3) * |h + t| - (2 * lam + 1) * ((M:ℝ) * d))]
    have e2 : ((2 * lam + 3) * |h + t|) ^ 2 = (2 * lam + 3) ^ 2 * (h + t) ^ 2 := by
      rw [mul_pow, sq_abs]
    have e3 : ((2 * lam + 1) * ((M:ℝ) * d)) ^ 2 = (2 * lam + 1) ^ 2 * ((M:ℝ) ^ 2 * d ^ 2) := by ring
    nlinarith
  have hfin : d ^ 2 + (a - b) ^ 2 ≤ K * (d ^ 2 + (f x - h - b) ^ 2) := by
    have e1 : (a - b) ^ 2 = (lam * h - t) ^ 2 := by rw [ha, htb]; ring_nf
    have e2 : (f x - h - b) ^ 2 = (h + t) ^ 2 := by rw [htb]; ring
    rw [e1, e2, hK]
    have hMd : 0 ≤ (M:ℝ) ^ 2 * d ^ 2 := by positivity
    nlinarith [sq_nonneg (h + t), mul_nonneg (sq_nonneg (2 * lam + 3)) (sq_nonneg d), mul_nonneg (sq_nonneg (2 * lam + 1)) (mul_nonneg (sq_nonneg (M:ℝ)) (sq_nonneg (h + t)))]
  rw [← Real.sqrt_mul hK0.le]
  exact Real.sqrt_le_sqrt hfin


