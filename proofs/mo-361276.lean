import OMAStatements.S_mo_361276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  -- root of the polynomial
  have hcont : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by fun_prop
  have h2n : (2 : ℝ) ^ n ≥ 2 := by
    calc (2 : ℝ) ^ n ≥ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hn
      _ = 2 := by norm_num
  have hivt := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 1)
      ((fun b : ℝ => b ^ (n + 1) - b ^ n - 1) 2) := by
    simp only [one_pow, pow_succ]
    constructor
    · norm_num
    · nlinarith
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := hivt h0
  simp only at hb
  have hb1' : 1 < b := by
    rcases hb1.lt_or_eq with h | h
    · exact h
    · subst h; simp at hb
  have hbpos : 0 < b := by linarith
  set r : ℝ := 1 / b with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hbpos]; exact hb1'
  have hrb : r * b = 1 := by rw [hr]; field_simp
  set T : ℕ → ℝ := fun k => r * (1 - r ^ k) / (1 - r) with hT
  have hT0 : T 0 = 0 := by simp [hT]
  have hTs : ∀ k, T (k + 1) = r * (T k + 1) := by
    intro k
    have : (1 - r) ≠ 0 := by linarith
    simp only [hT]
    field_simp
    ring
  have hTnn : ∀ k, 0 ≤ T k := by
    intro k
    simp only [hT]
    apply div_nonneg
    · apply mul_nonneg hr0.le
      linarith [pow_le_one₀ hr0.le hr1.le (n := k)]
    · linarith
  set a : ℝ := b ^ (-(1 / (1 + T n))) with ha
  have hapos : 0 < a := Real.rpow_pos_of_pos hbpos _
  -- iterate formula
  have hiter : ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      ((fun y : ℝ => (y / a) ^ (1 / b))^[k] x) = a ^ (-(T k)) * x ^ (r ^ k) := by
    intro k
    induction k with
    | zero => intro x hx; simp [hT0]
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ih x hx]
      have hpos : 0 < a ^ (-(T k)) * x ^ (r ^ k) :=
        mul_pos (Real.rpow_pos_of_pos hapos _) (Real.rpow_pos_of_pos hx _)
      show (a ^ (-(T k)) * x ^ (r ^ k) / a) ^ (1 / b) = _
      rw [← hr, Real.div_rpow hpos.le hapos.le, Real.mul_rpow (Real.rpow_pos_of_pos hapos _).le
        (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hapos.le, ← Real.rpow_mul hx.le]
      rw [mul_div_right_comm, ← Real.rpow_sub hapos]
      have e : -T k * r - r = -T (k + 1) := by rw [hTs]; ring
      rw [e, pow_succ]
  have hbn : 0 < b ^ n := pow_pos hbpos n
  have hrn : r ^ n = b - 1 := by
    rw [hr, one_div_pow, one_div, inv_eq_iff_eq_inv, ← one_div, eq_div_iff (by linarith)]
    have : b ^ (n + 1) = b ^ n * b := pow_succ b n
    nlinarith
  have ha1 : a ^ (1 + T n) = 1 / b := by
    rw [ha, ← Real.rpow_mul hbpos.le]
    have : -(1 / (1 + T n)) * (1 + T n) = -1 := by
      have : (1 + T n) ≠ 0 := by linarith [hTnn n]
      field_simp
    rw [this, Real.rpow_neg_one, one_div]
  have hab : a ^ (-(T n)) = a * b := by
    have e1 : a ^ (-(T n)) = a ^ (1 : ℝ) * a ^ (-(1 + T n)) := by
      rw [← Real.rpow_add hapos]; congr 1; ring
    rw [e1, Real.rpow_neg hapos.le, ha1, Real.rpow_one]
    field_simp
  refine ⟨a, b, hapos, hbpos, hb, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ hapos.ne', one_div, Real.rpow_rpow_inv hx.le hbpos.ne']
  · intro y hy
    rw [one_div, Real.rpow_inv_rpow (div_pos hy hapos).le hbpos.ne']
    field_simp
  · intro x hx
    have hd := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a
    refine hd.congr_deriv ?_
    rw [hiter n x hx, hab, hrn]
    ring
