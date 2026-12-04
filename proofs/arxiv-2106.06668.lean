import OMAStatements.S_arxiv_2106_06668

-- Problem: Spherical CR uniformization of the magic 3-manifold
-- Upstream: formal-conjectures statements/arxiv-2106.06668.lean:0 (declaration OMA.S_arxiv_2106_06668.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.core (X y u T M r : ℝ) (hu : 0 ≤ u) (hr : 0 < r) (hr2 : r ^ 2 = 1 / 3)
    (hM : 1 ≤ M ^ 2)
    (E1 : (X ^ 2 + y ^ 2 + u) ^ 2 + T ^ 2 = 16 / 9)
    (E2 : ((X + 2 * M) ^ 2 + y ^ 2 + u) ^ 2 + (T - 8 * M * r - 4 * M * y) ^ 2 = 16 / 9) :
    False := by
  have hA0 : 0 ≤ X ^ 2 + y ^ 2 + u := by positivity
  have hA1 : 0 ≤ (X + 2 * M) ^ 2 + y ^ 2 + u := by positivity
  set A0 := X ^ 2 + y ^ 2 + u with hA0d
  set A1 := (X + 2 * M) ^ 2 + y ^ 2 + u with hA1d
  have h1 : A0 ≤ 4 / 3 := by
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg T]
  have h2 : A1 ≤ 4 / 3 := by
    by_contra h
    rw [not_le] at h
    nlinarith [sq_nonneg (T - 8 * M * r - 4 * M * y)]
  have h3 : y ^ 2 ≤ 1 / 3 := by
    nlinarith [sq_nonneg (2 * X + 2 * M)]
  have h4 : -r ≤ y := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have h5 : 2 + 2 * y ^ 2 ≤ A0 + A1 := by
    nlinarith [sq_nonneg (X + M)]
  have h6 : (8 * M * r + 4 * M * y) ^ 2 ≤ 64 / 9 - (A0 + A1) ^ 2 := by
    nlinarith [sq_nonneg (2 * T - (8 * M * r + 4 * M * y)), sq_nonneg (A0 - A1)]
  have h7 : (8 * r + 4 * y) ^ 2 ≤ (8 * M * r + 4 * M * y) ^ 2 := by
    have : (8 * M * r + 4 * M * y) ^ 2 = M ^ 2 * (8 * r + 4 * y) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg (8 * r + 4 * y)]
  have h8 : (2 + 2 * y ^ 2) ^ 2 ≤ (A0 + A1) ^ 2 := by
    have : 0 ≤ 2 + 2 * y ^ 2 := by positivity
    exact pow_le_pow_left₀ this h5 2
  have h9 : 0 ≤ r * (y + r) := mul_nonneg hr.le (by linarith)
  have e1 : (8 * r + 4 * y) ^ 2 = 64 * r ^ 2 + 64 * (r * y) + 16 * y ^ 2 := by ring
  have e2 : (y + r) ^ 2 = y ^ 2 + 2 * (r * y) + r ^ 2 := by ring
  have e3 : r * (y + r) = r * y + r ^ 2 := by ring
  have e4 : (2 + 2 * y ^ 2) ^ 2 = 4 + 8 * y ^ 2 + 4 * (y ^ 2) ^ 2 := by ring
  have p1 := sq_nonneg (y + r)
  have p2 := sq_nonneg (y ^ 2)
  rw [e1] at h7
  rw [e2] at p1
  rw [e3] at h9
  rw [e4] at h8
  linarith

lemma OMA.intsq (j k : ℤ) (h : j ≠ k) : (1 : ℝ) ≤ ((k : ℝ) - (j : ℝ)) ^ 2 := by
  have h1 : (1 : ℤ) ≤ (k - j) ^ 2 := by
    have : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have := Int.one_le_abs this
    nlinarith [sq_abs (k - j)]
  exact_mod_cast h1

lemma OMA.rfacts : (0 : ℝ) < 1 / Real.sqrt 3 ∧ (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
  have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

open OMA.S_arxiv_2106_06668 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  obtain ⟨hr, hr2⟩ := OMA.rfacts
  constructor
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨hu, E1⟩ ⟨-, E2⟩
    refine OMA.core (x + 2 * (j : ℝ)) y u (t - 8 * (j : ℝ) / Real.sqrt 3 - 4 * (j : ℝ) * y)
      ((k : ℝ) - (j : ℝ)) (1 / Real.sqrt 3) hu hr hr2 (OMA.intsq j k hjk) E1 ?_
    rw [← E2]
    ring
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨hu, E1⟩ ⟨-, E2⟩
    refine OMA.core (-(x + 2 * (j : ℝ))) (-(y + 2 / Real.sqrt 3)) u
      (t - 4 * (j : ℝ) * y + 4 * x / Real.sqrt 3)
      (-((k : ℝ) - (j : ℝ))) (1 / Real.sqrt 3) hu hr hr2 (by rw [neg_sq]; exact OMA.intsq j k hjk) ?_ ?_
    · rw [← E1]; ring
    · rw [← E2]; ring
