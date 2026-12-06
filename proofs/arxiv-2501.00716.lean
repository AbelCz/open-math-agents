import OMAStatements.S_arxiv_2501_00716

-- Problem: In Search of a Hidden Curve
-- Upstream: formal-conjectures statements/arxiv-2501.00716.lean:0 (declaration OMA.S_arxiv_2501_00716.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2501_00716 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  have R : ∀ n m : ℕ, (hxi (n + 1)).coeff (m + 3) =
      ((m + 1 : ℕ) : ℤ) * (hxi n).coeff (m + 1) - ((m + 2 : ℕ) : ℤ) * (hxi n).coeff (m + 2) := by
    intro n m
    have e : hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
      simp only [hxi]; ring
    rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    simp only [coeff_derivative]
    have h1 : (3 : ℕ) ≤ m + 3 := by omega
    have h2 : (2 : ℕ) ≤ m + 3 := by omega
    rw [if_pos h1, if_pos h2]
    have h3 : m + 3 - 3 = m := by omega
    have h4 : m + 3 - 2 = m + 1 := by omega
    rw [h3, h4]
    push_cast
    ring
  have R2 : ∀ n : ℕ, (hxi (n + 1)).coeff 2 = - (hxi n).coeff 1 := by
    intro n
    have e : hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
      simp only [hxi]; ring
    rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    simp only [coeff_derivative]
    norm_num
  have R1 : ∀ n : ℕ, (hxi (n + 1)).coeff 1 = 0 := by
    intro n
    have e : hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
      simp only [hxi]; ring
    rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have R0 : ∀ n : ℕ, (hxi (n + 1)).coeff 0 = 0 := by
    intro n
    have e : hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
      simp only [hxi]; ring
    rw [e, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have P : ∀ k : ℕ,
      (∀ m ≤ k + 1, (hxi (k + 1)).coeff m = 0) ∧
      (hxi (k + 1)).coeff (k + 2) = (-1) ^ (k + 1) * ((k + 1).factorial : ℤ) ∧
      (∀ m, 2 * k + 3 < m → (hxi (k + 1)).coeff m = 0) ∧
      (hxi (k + 1)).coeff (2 * k + 3) = ((2 * k + 1).doubleFactorial : ℤ) ∧
      3 * (hxi (k + 1)).coeff (2 * k + 2) = -((2 * k + 3).doubleFactorial : ℤ) := by
    intro k
    induction k with
    | zero =>
      have e : hxi 1 = X ^ 3 - X ^ 2 := by
        simp only [hxi, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one]; ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        rw [e, coeff_sub, coeff_X_pow, coeff_X_pow]
        interval_cases m <;> simp
      · rw [e, coeff_sub, coeff_X_pow, coeff_X_pow]; simp
      · intro m hm
        rw [e, coeff_sub, coeff_X_pow, coeff_X_pow]
        have h1 : m ≠ 3 := by omega
        have h2 : m ≠ 2 := by omega
        simp [h1, h2]
      · rw [e, coeff_sub, coeff_X_pow, coeff_X_pow]; simp
      · rw [e, coeff_sub, coeff_X_pow, coeff_X_pow]; simp [Nat.doubleFactorial]
    | succ k ih =>
      obtain ⟨ha, hb, hc, hd, he⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        rcases m with _ | _ | _ | m
        · exact R0 _
        · exact R1 _
        · rw [R2]; exact neg_eq_zero.mpr (ha 1 (by omega))
        · have h := R (k + 1) m
          rw [show m + 1 + 1 + 1 = m + 3 from rfl, h]
          rw [ha (m + 1) (by omega), ha (m + 2) (by omega)]; simp
      · have h := R (k + 1) k
        rw [show k + 1 + 2 = k + 3 from rfl, h]
        rw [ha (k + 1) (by omega), hb]
        have hf : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ _
        rw [hf]
        push_cast
        ring
      · intro m hm
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
        rw [R, hc (j + 1) (by omega), hc (j + 2) (by omega)]; simp
      · have h := R (k + 1) (2 * k + 2)
        rw [show 2 * (k + 1) + 3 = 2 * k + 2 + 3 by omega, h]
        rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega, hc (2 * k + 4) (by omega),
          show 2 * k + 2 + 1 = 2 * k + 3 by omega, hd]
        have hf : (2 * k + 3).doubleFactorial = (2 * k + 3) * (2 * k + 1).doubleFactorial :=
          Nat.doubleFactorial_add_two (2 * k + 1)
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hf]
        push_cast
        ring
      · have h := R (k + 1) (2 * k + 1)
        rw [show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by omega, h]
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 1 + 2 = 2 * k + 3 by omega, hd]
        have hf : (2 * k + 5).doubleFactorial = (2 * k + 5) * (2 * k + 3).doubleFactorial :=
          Nat.doubleFactorial_add_two (2 * k + 3)
        have hg : (2 * k + 3).doubleFactorial = (2 * k + 3) * (2 * k + 1).doubleFactorial :=
          Nat.doubleFactorial_add_two (2 * k + 1)
        rw [show 2 * (k + 1) + 3 = 2 * k + 5 by omega, hf, hg]
        have he' : 3 * (hxi (k + 1)).coeff (2 * k + 2) = -((2 * k + 3) * (2 * k + 1).doubleFactorial : ℤ) := by
          rw [he, hg]; push_cast; ring
        push_cast
        linear_combination ((2 * (k : ℤ) + 2)) * he'
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ha, hb, hc, hd, he⟩ := P k
  have hdeg : (hxi (k + 1)).natDegree = 2 * k + 3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr hc
    · rw [hd]; exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdeg]; ring
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]; exact hd
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact he
  · exact hb
  · intro m hm; exact ha m hm
  · intro h2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨_, hb', _, _, _⟩ := P j
    have h := R (j + 1) (j + 1)
    rw [show j + 1 + 1 + 2 = j + 1 + 3 by omega, h, show j + 1 + 1 = j + 2 from rfl, hb']
    have e1 : j + 2 - 1 = j + 1 := by omega
    have e2 : j + 2 + 1 = j + 1 + 2 := rfl
    have hf : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
    rw [e1, e2, hf]
    push_cast
    ring


