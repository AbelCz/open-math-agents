import OMAStatements.S_mo_347610

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have h3 : 3 ^ n = ∑ k ∈ Finset.range (n + 1), 1 ^ k * 2 ^ (n - k) * (n.choose k) := by
    have := add_pow (1 : ℕ) 2 n
    have e : (3:ℕ) ^ n = (1 + 2) ^ n := by norm_num
    rw [e, this]
    simp
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - n / 3) * n.choose k
      ≤ ∑ k ∈ Finset.range (n / 3 + 1), 1 ^ k * 2 ^ (n - k) * (n.choose k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ n / 3 := by simpa [Nat.lt_succ_iff] using hk
        rw [one_pow, one_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ ∑ k ∈ Finset.range (n + 1), 1 ^ k * 2 ^ (n - k) * (n.choose k) := by
        apply Finset.sum_le_sum_of_subset
        intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
    _ = 3 ^ n := h3.symm
