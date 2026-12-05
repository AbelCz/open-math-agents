import OMAStatements.S_mo_448902

open OMA.S_mo_448902

lemma pow_diff_le {K : Type*} [NormedField K] (a b : K) (M : ℝ) (hM : 1 ≤ M)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    have h1 : ‖a * (a ^ k - b ^ k)‖ ≤ M * (k * M ^ k * ‖a - b‖) := by
      rw [norm_mul]
      exact mul_le_mul ha ih (norm_nonneg _) (by linarith)
    have h2 : ‖(a - b) * b ^ k‖ ≤ ‖a - b‖ * M ^ k := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb k) (norm_nonneg _)
    have h3 : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM (Nat.le_succ k)
    have h4 : 0 ≤ ‖a - b‖ := norm_nonneg _
    calc ‖a * (a ^ k - b ^ k) + (a - b) * b ^ k‖
        ≤ ‖a * (a ^ k - b ^ k)‖ + ‖(a - b) * b ^ k‖ := norm_add_le _ _
      _ ≤ M * (k * M ^ k * ‖a - b‖) + ‖a - b‖ * M ^ k := add_le_add h1 h2
      _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖a - b‖ := by
        push_cast
        have : M * (k * M ^ k * ‖a - b‖) = k * M ^ (k + 1) * ‖a - b‖ := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  obtain ⟨p0, q0, hq0, ⟨C, hC⟩, h0⟩ := hf 1 one_pos
  set M : ℝ := max 1 (|C| + 1) + 1 with hMdef
  have hM1 : 1 ≤ M := by have := le_max_left 1 (|C| + 1); linarith
  have hfM : ∀ x ∈ D, ‖f x‖ ≤ M - 1 := by
    intro x hx
    have h1 := h0 x hx
    have h2 := hC x hx
    have h3 : ‖f x‖ ≤ ‖f x - p0.eval x / q0.eval x‖ + ‖p0.eval x / q0.eval x‖ := by
      calc ‖f x‖ = ‖(f x - p0.eval x / q0.eval x) + p0.eval x / q0.eval x‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have h4 := le_max_right 1 (|C| + 1)
    have h5 := le_abs_self C
    linarith
  intro ε hε
  have hpos : 0 < (n : ℝ) * M ^ n := by positivity
  obtain ⟨p, q, hq, ⟨C', hC'⟩, hp⟩ := hf (min 1 (ε / ((n : ℝ) * M ^ n))) (lt_min one_pos (by positivity))
  refine ⟨p ^ n, q ^ n, ?_, ⟨M ^ n, ?_⟩, ?_⟩
  · intro x hx
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hq x hx)
  · intro x hx
    simp only [Polynomial.eval_pow, ← div_pow, norm_pow]
    have h1 := hp x hx
    have h2 := hfM x hx
    have h3 : ‖p.eval x / q.eval x‖ ≤ ‖f x‖ + ‖f x - p.eval x / q.eval x‖ := by
      calc ‖p.eval x / q.eval x‖ = ‖f x - (f x - p.eval x / q.eval x)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h4 := min_le_left 1 (ε / ((n : ℝ) * M ^ n))
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
  · intro x hx
    simp only [Polynomial.eval_pow, ← div_pow]
    have h1 := hp x hx
    have h2 := hfM x hx
    have h4 := min_le_left 1 (ε / ((n : ℝ) * M ^ n))
    have h5 := min_le_right 1 (ε / ((n : ℝ) * M ^ n))
    have hR : ‖p.eval x / q.eval x‖ ≤ M := by
      have h3 : ‖p.eval x / q.eval x‖ ≤ ‖f x‖ + ‖f x - p.eval x / q.eval x‖ := by
        calc ‖p.eval x / q.eval x‖ = ‖f x - (f x - p.eval x / q.eval x)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith
    have := pow_diff_le (f x) (p.eval x / q.eval x) M hM1 (by linarith) hR n
    calc ‖f x ^ n - (p.eval x / q.eval x) ^ n‖ ≤ n * M ^ n * ‖f x - p.eval x / q.eval x‖ := this
      _ < n * M ^ n * min 1 (ε / ((n : ℝ) * M ^ n)) := mul_lt_mul_of_pos_left h1 hpos
      _ ≤ n * M ^ n * (ε / ((n : ℝ) * M ^ n)) := mul_le_mul_of_nonneg_left h5 hpos.le
      _ = ε := by field_simp
