import OMAStatements.S_arxiv_2006_13083
open OMA.S_arxiv_2006_13083 Polynomial

theorem case0 (f : Polynomial ℤ) (h : f.coeff 0 = 0) (m : ℕ) (n : ℕ) (hn : m < n) :
    (f ^ n).coeff m = 0 := by
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr h
  rw [hg, mul_pow, Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hn]

theorem case1 (g : Polynomial ℤ) (h : g.coeff 0 = 0) (m : ℕ) (n : ℕ) (hn : m ≤ n) :
    ((1 + g) ^ n).coeff m = ∑ k ∈ Finset.range (m + 1), (n.choose k : ℤ) * (g ^ k).coeff m := by
  rw [add_comm, add_pow, Polynomial.finset_sum_coeff]
  simp only [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (Nat.lt_succ_of_le hn) : m + 1 ≤ n + 1)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (m+1) (n+1))]
  · simp [mul_comm]
  · intro k hk
    obtain ⟨g', hg⟩ := Polynomial.X_dvd_iff.mpr h
    have : (g ^ k).coeff m = 0 := by
      rw [hg, mul_pow, Polynomial.coeff_X_pow_mul']
      have : ¬ k ≤ m := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [this]
    simp [this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  by_cases hj : 0 ≤ j
  · set m := j.toNat with hm
    have key : ∀ n, integerCoeff (f ^ n) j = (f ^ n).coeff m := by
      intro n; simp [integerCoeff, hj, hm]
    rcases hf with h0 | h1
    · refine ⟨0, m + 1, fun n hn => ?_⟩
      rw [key]; simp [case0 f h0 m n (by omega)]
    · obtain ⟨g, rfl⟩ : ∃ g, f = 1 + g := ⟨f - 1, by ring⟩
      have hg : g.coeff 0 = 0 := by simpa using h1
      refine ⟨∑ k ∈ Finset.range (m + 1), Polynomial.C ((g ^ k).coeff m / (k.factorial : ℚ)) * descPochhammer ℚ k, m, fun n hn => ?_⟩
      rw [key, case1 _ hg m n hn]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, hj]
