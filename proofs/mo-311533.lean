import OMAStatements.S_mo_311533
import Mathlib

open Real Filter Topology Stirling

lemma t_bounds (N : ℕ) (hN : 1 ≤ N) :
    1 / (12 * (N : ℝ) + 1) - 1 / (12 * ((N : ℝ) + 1) + 1)
        < Real.log (stirlingSeq N) - Real.log (stirlingSeq (N + 1)) ∧
    Real.log (stirlingSeq N) - Real.log (stirlingSeq (N + 1))
        < 1 / (12 * (N : ℝ)) - 1 / (12 * ((N : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hs := log_stirlingSeq_sdiff_hasSum m
  have hj : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  set j : ℝ := ((m + 1 : ℕ) : ℝ) with hjdef
  have hx0 : 0 < (1 / (2 * j + 1)) ^ 2 := by positivity
  have hx1 : (1 / (2 * j + 1)) ^ 2 < 1 := by
    have : 1 < 2 * j + 1 := by linarith
    have h2 : 1 / (2 * j + 1) < 1 := by
      rw [div_lt_one (by linarith)]; exact this
    have h3 : 0 ≤ 1 / (2 * j + 1) := by positivity
    nlinarith
  constructor
  · have h1 := sum_le_hasSum (Finset.range 1) (fun i _ => by positivity) hs
    simp only [Finset.sum_range_one] at h1
    have h2 : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * ((1 / (2 * j + 1)) ^ 2) ^ ((0 + 1 : ℕ) : ℕ)
        = 1 / 3 * (1 / (2 * j + 1)) ^ 2 := by norm_num
    rw [h2] at h1
    have h3 : 1 / (12 * j + 1) - 1 / (12 * (j + 1) + 1) < 1 / 3 * (1 / (2 * j + 1)) ^ 2 := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_pow, one_pow,
        ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hj]
    have e : (m + 1 + 1 : ℕ) = m + 2 := rfl
    simp only [Nat.succ_eq_add_one, e] at *
    push_cast at *
    linarith
  · set x2 : ℝ := (1 / (2 * j + 1)) ^ 2 with hx2
    have hg : HasSum (fun k : ℕ => 1 / 3 * x2 ^ (k + 1)) (1 / 3 * (x2 / (1 - x2))) := by
      have h := (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (1 / 3 * x2)
      have e1 : (fun k : ℕ => 1 / 3 * x2 ^ (k + 1)) = fun i : ℕ => 1 / 3 * x2 * x2 ^ i := by
        funext k; rw [pow_succ]; ring
      have e2 : 1 / 3 * (x2 / (1 - x2)) = 1 / 3 * x2 * (1 - x2)⁻¹ := by
        rw [div_eq_mul_inv]; ring
      rw [e1, e2]; exact h
    have hle : ∀ k : ℕ, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * x2 ^ (k + 1) ≤ 1 / 3 * x2 ^ (k + 1) := by
      intro k
      have hp : 0 ≤ x2 ^ (k + 1) := by positivity
      have : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      exact mul_le_mul_of_nonneg_right this hp
    have hi : (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * x2 ^ (1 + 1) < 1 / 3 * x2 ^ (1 + 1) := by
      have hp : 0 < x2 ^ (1 + 1) := by positivity
      have : (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        push_cast; norm_num
      exact mul_lt_mul_of_pos_right this hp
    have hlt := hasSum_lt (i := 1) hle hi hs hg
    have h3 : 1 / 3 * (x2 / (1 - x2)) = 1 / (12 * j) - 1 / (12 * (j + 1)) := by
      rw [hx2]
      have hne : (2 * j + 1) ≠ 0 := by positivity
      have hne2 : 1 - (1 / (2 * j + 1)) ^ 2 ≠ 0 := by linarith
      have hjp : 0 < j := by linarith
      have hj0 : j ≠ 0 := hjp.ne'
      have hj1 : j + 1 ≠ 0 := by linarith
      have h4 : (j * 4 + j ^ 2 * 4) ≠ 0 := by nlinarith
      field_simp
      linear_combination 3 * (inv_mul_cancel₀ h4)
    have e : (m + 1 + 1 : ℕ) = m + 2 := rfl
    simp only [Nat.succ_eq_add_one, e] at *
    push_cast at *
    linarith

lemma tele (n : ℕ) (hn : 1 ≤ n) : ∀ N : ℕ, n ≤ N →
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * (N : ℝ) + 1) ≤ Real.log (stirlingSeq n) - Real.log (stirlingSeq N) ∧
    Real.log (stirlingSeq n) - Real.log (stirlingSeq N) ≤ 1 / (12 * (n : ℝ)) - 1 / (12 * (N : ℝ)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    obtain ⟨h1, h2⟩ := t_bounds N (le_trans hn hN)
    push_cast
    constructor <;> linarith [ih.1, ih.2, h1, h2]

lemma r_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) ≤ Real.log (stirlingSeq n) - Real.log (√π) ∧
    Real.log (stirlingSeq n) - Real.log (√π) ≤ 1 / (12 * (n : ℝ)) := by
  have hlim : Tendsto (fun N : ℕ => Real.log (stirlingSeq N)) atTop (𝓝 (Real.log (√π))) :=
    ((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto).comp tendsto_stirlingSeq_sqrt_pi
  have hlim2 : Tendsto (fun N : ℕ => Real.log (stirlingSeq n) - Real.log (stirlingSeq N)) atTop
      (𝓝 (Real.log (stirlingSeq n) - Real.log (√π))) := tendsto_const_nhds.sub hlim
  have hz1 : Tendsto (fun N : ℕ => (1 : ℝ) / (12 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hz2 : Tendsto (fun N : ℕ => (1 : ℝ) / (12 * (N : ℝ))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  constructor
  · have := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hz1) hlim2
      (Filter.eventually_atTop.2 ⟨n, fun N hN => (tele n hn N hN).1⟩)
    simpa using this
  · have := le_of_tendsto_of_tendsto hlim2 (tendsto_const_nhds.sub hz2)
      (Filter.eventually_atTop.2 ⟨n, fun N hN => (tele n hn N hN).2⟩)
    simpa using this

lemma r_strict (n : ℕ) (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < Real.log (stirlingSeq n) - Real.log (√π) ∧
    Real.log (stirlingSeq n) - Real.log (√π) < 1 / (12 * (n : ℝ)) := by
  obtain ⟨h1, h2⟩ := t_bounds n hn
  obtain ⟨h3, h4⟩ := r_bounds (n + 1) (by omega)
  push_cast at h3 h4
  constructor
  · have : (12 * ((n : ℝ) + 1) + 1) = 12 * ((n : ℝ) + 1) + 1 := rfl
    linarith
  · linarith

lemma id1 (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ) + c)
      = √π * Real.exp c * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_mul (by norm_num) π, Real.sqrt_mul (by norm_num) (n : ℝ),
    Real.rpow_add hnpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.exp_add, Real.exp_neg,
    div_pow, ← Real.exp_nat_mul, mul_one]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨h1, h2⟩ := r_strict n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hs : 0 < stirlingSeq n := by
    unfold stirlingSeq; positivity
  have hfac : (n.factorial : ℝ) = stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    unfold stirlingSeq
    field_simp
  have hsqrt : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [id1 n hn, id1 n hn, hfac]
  constructor
  · apply mul_lt_mul_of_pos_right _ hD
    have : Real.log (√π * Real.exp (1 / (12 * (n : ℝ) + 1))) < Real.log (stirlingSeq n) := by
      rw [Real.log_mul hsqrt.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
    exact (Real.log_lt_log_iff (by positivity) hs).1 this
  · apply mul_lt_mul_of_pos_right _ hD
    have : Real.log (stirlingSeq n) < Real.log (√π * Real.exp (1 / (12 * (n : ℝ)))) := by
      rw [Real.log_mul hsqrt.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
    exact (Real.log_lt_log_iff hs (by positivity)).1 this
