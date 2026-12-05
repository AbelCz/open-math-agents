import OMAStatements.S_mo_267209

lemma son52_inv (n k : ℕ) (hk : 0 < k) (h : k ≤ n) : (1 : ℚ) / n ≤ 1 / k :=
  one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast h)

lemma son52_pos (n : ℕ) (h : 2 ≤ n) : (0 : ℚ) < 1 / n := by
  have : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr hlt
  have hq : 2 ≤ q := by omega
  have hr : 2 ≤ r := by omega
  have pp := son52_pos p hp
  have pq := son52_pos q hq
  have pr := son52_pos r hr
  by_cases h4 : 4 ≤ p
  · have := son52_inv p 4 (by norm_num) h4
    have := son52_inv q 4 (by norm_num) (by omega)
    have := son52_inv r 4 (by norm_num) (by omega)
    push_cast at *
    linarith
  · have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl
    · by_cases h5 : 5 ≤ q
      · have := son52_inv q 5 (by norm_num) h5
        have := son52_inv r 5 (by norm_num) (by omega)
        push_cast at *
        linarith
      · have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
        rcases this with rfl | rfl | rfl
        · push_cast at *; linarith
        · by_cases h7 : 7 ≤ r
          · have := son52_inv r 7 (by norm_num) h7
            push_cast at *
            linarith
          · interval_cases r <;> norm_num at hlt
        · by_cases h5 : 5 ≤ r
          · have := son52_inv r 5 (by norm_num) h5
            push_cast at *
            linarith
          · interval_cases r <;> norm_num at hlt
    · by_cases h4 : 4 ≤ q
      · have := son52_inv q 4 (by norm_num) h4
        have := son52_inv r 4 (by norm_num) (by omega)
        push_cast at *
        linarith
      · have : q = 3 := by omega
        subst this
        by_cases h4 : 4 ≤ r
        · have := son52_inv r 4 (by norm_num) h4
          push_cast at *
          linarith
        · interval_cases r <;> norm_num at hlt
