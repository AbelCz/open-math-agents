import OMAStatements.S_arxiv_2103_02115

-- Problem: Rank bias for elliptic curves mod $p$
-- Upstream: formal-conjectures statements/arxiv-2103.02115.lean:0 (declaration OMA.S_arxiv_2103_02115.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2103_02115 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk ht
  have hn : (1:ℝ) ≤ n := by
    have : (0:ℤ) < n := by nlinarith [sq_nonneg t]
    exact_mod_cast this
  have hpos : (0:ℝ) < 4 * (n:ℝ) - (t:ℝ) ^ 2 := by
    have : (t:ℝ) ^ 2 < 4 * (n:ℝ) := by exact_mod_cast ht
    linarith
  set u := quadraticRoot t n 1 with hu
  set v := quadraticRoot t n (-1) with hv
  have hnormsq : ∀ sg : ℝ, sg ^ 2 = 1 → ‖quadraticRoot t n sg‖ = Real.sqrt n := by
    intro sg hsg
    have h := Complex.sq_norm (quadraticRoot t n sg)
    rw [Complex.normSq_apply] at h
    simp only [quadraticRoot] at h
    have e : ((t:ℝ) / 2) * ((t:ℝ) / 2) + (sg * Real.sqrt (4 * n - t ^ 2) / 2) * (sg * Real.sqrt (4 * n - t ^ 2) / 2) = n := by
      have hs := Real.sq_sqrt hpos.le
      calc _ = (t:ℝ)^2 / 4 + sg ^ 2 * (Real.sqrt (4 * n - t ^ 2)) ^ 2 / 4 := by ring
        _ = n := by rw [hs, hsg]; ring
    have : ‖quadraticRoot t n sg‖ ^ 2 = (n:ℝ) := by
      simp only [quadraticRoot] at h ⊢
      rw [h]; exact e
    rw [← Real.sqrt_sq (norm_nonneg _), this]
  have hnu : ‖u‖ = Real.sqrt n := hnormsq 1 (by norm_num)
  have hnv : ‖v‖ = Real.sqrt n := hnormsq (-1) (by norm_num)
  have huv : u - v ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [hu, hv, quadraticRoot, Complex.sub_im, Complex.zero_im] at this
    have hs : 0 < Real.sqrt (4 * (n:ℝ) - (t:ℝ) ^ 2) := Real.sqrt_pos.2 hpos
    linarith
  have hgeom := geom_sum₂_mul u v (k - 1)
  have hform : traceFactor k t n = ∑ i ∈ Finset.range (k - 1), u ^ i * v ^ (k - 1 - 1 - i) := by
    have e : traceFactor k t n = (u ^ (k - 1) - v ^ (k - 1)) / (u - v) := rfl
    rw [e, ← hgeom]
    field_simp
  rw [hform]
  have hs1 : (1:ℝ) ≤ Real.sqrt n := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn
  have h1 : ‖∑ i ∈ Finset.range (k - 1), u ^ i * v ^ (k - 1 - 1 - i)‖ ≤
      ((k - 1 : ℕ) : ℝ) * Real.sqrt n ^ (k - 1) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.range (k - 1), ‖u ^ i * v ^ (k - 1 - 1 - i)‖ ≤ Real.sqrt n ^ (k - 1) := by
      intro i hi
      rw [norm_mul, norm_pow, norm_pow, hnu, hnv, ← pow_add]
      have hi' := Finset.mem_range.1 hi
      have : i + (k - 1 - 1 - i) ≤ k - 1 := by omega
      exact pow_le_pow_right₀ hs1 this
    calc _ ≤ ∑ i ∈ Finset.range (k - 1), Real.sqrt n ^ (k - 1) := Finset.sum_le_sum this
      _ = _ := by simp
  have h2 : (4 * (n:ℝ)) ^ (((k:ℝ) - 1) / 2) = 2 ^ (k - 1) * Real.sqrt n ^ (k - 1) := by
    have e1 : (4 * (n:ℝ)) = (2 * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (((2:ℕ):ℝ) * (((k:ℝ) - 1) / 2)) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Real.rpow_natCast, mul_pow]
  rw [h2]
  have h3 : ((k - 1 : ℕ) : ℝ) < 2 * 2 ^ (k - 1) := by
    have : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    have : ((k - 1 : ℕ) : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith [pow_pos (show (0:ℝ) < 2 by norm_num) (k - 1)]
  have hp : 0 < Real.sqrt n ^ (k - 1) := by positivity
  calc _ ≤ ((k - 1 : ℕ) : ℝ) * Real.sqrt n ^ (k - 1) := h1
    _ < (2 * 2 ^ (k - 1)) * Real.sqrt n ^ (k - 1) := by exact mul_lt_mul_of_pos_right h3 hp
    _ = _ := by ring
