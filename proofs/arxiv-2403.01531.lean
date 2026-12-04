import OMAStatements.S_arxiv_2403_01531

open OMA.S_arxiv_2403_01531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  -- if (a^2 + r)^2 + s^2 = 1 with r ≥ 0 then a^2 + r ≤ 1
  have key : ∀ a r s : ℝ, 0 ≤ r → (a ^ 2 + r) ^ 2 + s ^ 2 = 1 → a ^ 2 + r ≤ 1 := by
    intro a r s hr h
    by_contra hc
    push_neg at hc
    nlinarith [sq_nonneg a, sq_nonneg s]
  have bnd : ∀ a : ℝ, a ^ 2 ≤ 1 → -1 ≤ a ∧ a ≤ 1 := by
    intro a h
    constructor <;> nlinarith
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, h⟩ ⟨hh, h0⟩ ⟨-, h1⟩
    simp only [Int.cast_zero, mul_zero, add_zero, zero_mul, sub_zero] at h0 h1
    have a0 := key x (y ^ 2 + h) t (by positivity) (by rw [← h0]; ring)
    have a1 := key (x + 2 * (k : ℝ)) (y ^ 2 + h) (t - 4 * (k : ℝ) * y) (by positivity)
      (by rw [← h1]; ring)
    have b0 := bnd x (by nlinarith [sq_nonneg y])
    have b1 := bnd (x + 2 * (k : ℝ)) (by nlinarith [sq_nonneg y])
    rcases le_abs.1 hk with h2 | h2
    · have : (2 : ℝ) ≤ k := by exact_mod_cast h2
      linarith [b0.1, b1.2]
    · have : (2 : ℝ) ≤ -(k : ℝ) := by exact_mod_cast h2
      linarith [b0.2, b1.1]
  · ext ⟨x, y, t, h⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hh, h0⟩, ⟨-, h1⟩⟩
      simp only [Int.cast_zero, mul_zero, add_zero, zero_mul, sub_zero, Int.cast_one, mul_one] at h0 h1
      have a0 := key x (y ^ 2 + h) t (by positivity) (by rw [← h0]; ring)
      have a1 := key (x + 2) (y ^ 2 + h) (t - 4 * y) (by positivity)
        (by rw [← h1]; ring)
      have b0 := bnd x (by nlinarith [sq_nonneg y])
      have b1 := bnd (x + 2) (by nlinarith [sq_nonneg y])
      have hx : x = -1 := by linarith [b0.1, b1.2]
      subst hx
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      subst hy
      have hh0 : h = 0 := by linarith
      subst hh0
      have ht : t = 0 := by nlinarith [sq_nonneg t]
      exact ⟨rfl, rfl, ht, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      constructor <;> constructor <;> norm_num
