import OMAStatements.S_arxiv_2309_07879

-- Problem: Acceleration by Stepsize Hedging I: Multi-Step Descent and the Silver Stepsize Schedule
-- Upstream: formal-conjectures statements/arxiv-2309.07879.lean:0 (declaration OMA.S_arxiv_2309_07879.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.step (z s : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = 1 + (1 - z) ^ 2) :
    0 < z * (1 - z + s) ∧ z * (1 - z + s) ≤ 1 ∧
      (1 - z * (1 - z + s)) / (1 + z * (1 - z + s)) ≤ ((1 - z) / (1 + z)) ^ 2 := by
  have hs1 : 1 ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg (1 - z)]
  have hA : s * z ≤ z + (1 - z) ^ 2 := by
    by_contra h
    rw [not_le] at h
    have h0 : 0 ≤ z + (1 - z) ^ 2 := by positivity
    have h2 : (z + (1 - z) ^ 2) ^ 2 < (s * z) ^ 2 := pow_lt_pow_left₀ h h0 (by norm_num)
    have h3 : (s * z) ^ 2 = (1 + (1 - z) ^ 2) * z ^ 2 := by rw [mul_pow, hs]
    nlinarith [sq_nonneg (1 - z)]
  have hB : 1 + z - z ^ 2 + z ^ 3 ≤ s * (1 + z ^ 2) := by
    by_contra h
    rw [not_le] at h
    have h0 : 0 ≤ s * (1 + z ^ 2) := by positivity
    have h2 : (s * (1 + z ^ 2)) ^ 2 < (1 + z - z ^ 2 + z ^ 3) ^ 2 :=
      pow_lt_pow_left₀ h h0 (by norm_num)
    have h3 : (s * (1 + z ^ 2)) ^ 2 = (1 + (1 - z) ^ 2) * (1 + z ^ 2) ^ 2 := by rw [mul_pow, hs]
    nlinarith [sq_nonneg ((1 - z) ^ 2)]
  have h1 : 0 < z * (1 - z + s) := by
    apply mul_pos hz0
    linarith
  have h2 : z * (1 - z + s) ≤ 1 := by nlinarith
  refine ⟨h1, h2, ?_⟩
  rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
  have hC : 2 * z ≤ z * (1 - z + s) * (1 + z ^ 2) := by
    have : 2 ≤ (1 - z + s) * (1 + z ^ 2) := by nlinarith
    nlinarith
  nlinarith

open OMA.S_arxiv_2309_07879 in
lemma OMA.inv (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) : 0 < silver κ i ∧ silver κ i ≤ 1 := by
  induction i with
  | zero =>
    simp only [silver]
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; exact hκ
  | succ i ih =>
    simp only [silver, nextSilver]
    have h := OMA.step (silver κ i) (Real.sqrt (1 + (1 - silver κ i) ^ 2)) ih.1 ih.2
      (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))
    exact ⟨h.1, h.2.1⟩

open OMA.S_arxiv_2309_07879 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ i
  obtain ⟨h0, h1⟩ := OMA.inv κ hκ i
  have h := OMA.step (silver κ i) (Real.sqrt (1 + (1 - silver κ i) ^ 2)) h0 h1
    (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))
  simp only [rate, silver, nextSilver]
  refine pow_le_pow_left₀ ?_ h.2.2 2
  apply div_nonneg
  · linarith [h.2.1]
  · linarith [h.1]
