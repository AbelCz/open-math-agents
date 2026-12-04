import OMAStatements.S_arxiv_2008_13149

namespace Fab4X
open Finset

theorem sumA (N M : ℕ) (hNM : N = 2 * M) (q : ℂ) (hqN : q ^ N = -1)
    (hq : ∀ s, 0 < s → s < N → q ^ (2 * s) ≠ 1) (s : ℕ) (hs0 : 0 < s) (hsN : s < N) :
    ∑ k ∈ range M, ((q ^ (2 * k + 1)) ^ s + ((q ^ (2 * k + 1))⁻¹) ^ s) = 0 := by
  have h2N : q ^ (2 * N) = 1 := by
    rw [mul_comm, pow_mul, hqN]
    norm_num
  have hinv : ∀ k < M, (q ^ (2 * k + 1))⁻¹ = q ^ (2 * (M + (M - 1 - k)) + 1) := by
    intro k hk
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    have : 2 * k + 1 + (2 * (M + (M - 1 - k)) + 1) = 2 * N := by omega
    rw [this, h2N]
  have hfull : ∑ k ∈ range N, (q ^ (2 * k + 1)) ^ s = 0 := by
    have h1 : ∀ k, (q ^ (2 * k + 1)) ^ s = q ^ s * (q ^ (2 * s)) ^ k := by
      intro k
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have hg := geom_sum_mul (q ^ (2 * s)) N
    have h1' : (q ^ (2 * s)) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hqN, pow_mul]
      norm_num
    rw [h1', sub_self] at hg
    rcases mul_eq_zero.mp hg with h | h
    · rw [h, mul_zero]
    · exact absurd (sub_eq_zero.mp h) (hq s hs0 hsN)
  rw [Finset.sum_add_distrib]
  have h2 : ∑ k ∈ range M, ((q ^ (2 * k + 1))⁻¹) ^ s
      = ∑ k ∈ range M, (q ^ (2 * (M + k) + 1)) ^ s := by
    rw [← Finset.sum_range_reflect (fun k => (q ^ (2 * (M + k) + 1)) ^ s) M]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hinv k (Finset.mem_range.mp hk)]
  rw [h2, ← Finset.sum_range_add (fun k => (q ^ (2 * k + 1)) ^ s) M M]
  have : M + M = N := by omega
  rw [this]
  exact hfull

noncomputable def u (a b : ℂ) (j : ℕ) : ℂ := (a ^ (j + 1) - b ^ (j + 1)) / (a - b)

theorem u_zero (a b : ℂ) (hd : a - b ≠ 0) : u a b 0 = 1 := by
  unfold u
  simp only [zero_add, pow_one]
  exact div_self hd

theorem u_one (a b : ℂ) (hd : a - b ≠ 0) : u a b 1 = a ^ 1 + b ^ 1 := by
  unfold u
  rw [div_eq_iff hd]
  ring

theorem u_step (a b : ℂ) (hab : a * b = 1) (hd : a - b ≠ 0) (j : ℕ) :
    u a b (j + 2) = u a b j + (a ^ (j + 2) + b ^ (j + 2)) := by
  unfold u
  rw [div_eq_iff hd, add_mul, div_mul_cancel₀ _ hd]
  linear_combination (a ^ (j + 1) - b ^ (j + 1)) * hab

theorem sumB (N M : ℕ) (hNM : N = 2 * M) (q : ℂ) (hqN : q ^ N = -1)
    (hq : ∀ s, 0 < s → s < N → q ^ (2 * s) ≠ 1) :
    ∀ j, j < N → ∑ k ∈ range M, u (q ^ (2 * k + 1)) ((q ^ (2 * k + 1))⁻¹) j
      = if Even j then (M : ℂ) else 0 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hqN
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at hqN
    norm_num at hqN
  have hab : ∀ k, q ^ (2 * k + 1) * (q ^ (2 * k + 1))⁻¹ = 1 :=
    fun k => mul_inv_cancel₀ (pow_ne_zero _ hq0)
  have hd : ∀ k ∈ range M, q ^ (2 * k + 1) - (q ^ (2 * k + 1))⁻¹ ≠ 0 := by
    intro k hk h
    have hk' := Finset.mem_range.mp hk
    have h1 : q ^ (2 * k + 1) = (q ^ (2 * k + 1))⁻¹ := sub_eq_zero.mp h
    have h2 := hab k
    rw [← h1, ← pow_add] at h2
    apply hq (2 * k + 1) (by omega) (by omega)
    rw [← h2]
    congr 1
    ring
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    match j, ih, hj with
    | 0, _, _ =>
      rw [Finset.sum_congr rfl (fun k hk => u_zero _ _ (hd k hk))]
      simp
    | 1, _, hj =>
      rw [Finset.sum_congr rfl (fun k hk => u_one _ _ (hd k hk))]
      rw [sumA N M hNM q hqN hq 1 (by omega) hj]
      simp
    | (j + 2), ih, hj =>
      rw [Finset.sum_congr rfl (fun k hk => u_step _ _ (hab k) (hd k hk) j)]
      rw [Finset.sum_add_distrib, sumA N M hNM q hqN hq (j + 2) (by omega) hj, add_zero,
        ih j (by omega) (by omega)]
      have : Even (j + 2) ↔ Even j := by
        simp [Nat.even_add]
      simp only [this]

theorem termC (N : ℕ) (a b z : ℂ) (hab : a * b = 1) (haN : a ^ N = -1) (hbN : b ^ N = -1)
    (hd : a - b ≠ 0) (h1 : 1 - a * z ≠ 0) (h2 : 1 - b * z ≠ 0) :
    (1 + z ^ N) / ((1 - a * z) * (1 - b * z)) = ∑ j ∈ range N, z ^ j * u a b j := by
  have g1 : ∑ j ∈ range N, (a * z) ^ j = (1 + z ^ N) / (1 - a * z) := by
    rw [eq_div_iff h1, mul_comm, mul_neg_geom_sum, mul_pow, haN]
    ring
  have g2 : ∑ j ∈ range N, (b * z) ^ j = (1 + z ^ N) / (1 - b * z) := by
    rw [eq_div_iff h2, mul_comm, mul_neg_geom_sum, mul_pow, hbN]
    ring
  have h3 : ∑ j ∈ range N, z ^ j * u a b j
      = (a * ∑ j ∈ range N, (a * z) ^ j - b * ∑ j ∈ range N, (b * z) ^ j) / (a - b) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold u
    ring
  rw [h3, g1, g2]
  rw [div_eq_div_iff (mul_ne_zero h1 h2) hd]
  field_simp
  ring

theorem even_sum (M : ℕ) (z : ℂ) :
    ∑ j ∈ range (2 * M), (if Even j then z ^ j else 0) = ∑ i ∈ range M, z ^ (2 * i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [this, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have e1 : Even (2 * M) := ⟨M, by ring⟩
    have e2 : ¬ Even (2 * M + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨M, rfl⟩
    rw [if_pos e1, if_neg e2, add_zero]

theorem gen (N M : ℕ) (hNM : N = 2 * M) (hM : 0 < M) (q z : ℂ) (hqN : q ^ N = -1)
    (hq : ∀ s, 0 < s → s < N → q ^ (2 * s) ≠ 1) (hz : z ^ N ≠ -1) :
    (1 / (M : ℂ)) * ∑ k ∈ range M, (1 + z ^ N) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))
      = ∑ j ∈ range M, z ^ (2 * j) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hqN
    norm_num at hqN
  have hab : ∀ k, q ^ (2 * k + 1) * (q ^ (2 * k + 1))⁻¹ = 1 :=
    fun k => mul_inv_cancel₀ (pow_ne_zero _ hq0)
  have haN : ∀ k, (q ^ (2 * k + 1)) ^ N = -1 := by
    intro k
    rw [← pow_mul, mul_comm, pow_mul, hqN]
    exact Odd.neg_one_pow ⟨k, rfl⟩
  have hbN : ∀ k, ((q ^ (2 * k + 1))⁻¹) ^ N = -1 := by
    intro k
    rw [inv_pow, haN]
    norm_num
  have hd : ∀ k ∈ range M, q ^ (2 * k + 1) - (q ^ (2 * k + 1))⁻¹ ≠ 0 := by
    intro k hk h
    have hk' := Finset.mem_range.mp hk
    have h1 : q ^ (2 * k + 1) = (q ^ (2 * k + 1))⁻¹ := sub_eq_zero.mp h
    have h2 := hab k
    rw [← h1, ← pow_add] at h2
    apply hq (2 * k + 1) (by omega) (by omega)
    rw [← h2]
    congr 1
    ring
  have hne : ∀ a : ℂ, a ^ N = -1 → 1 - a * z ≠ 0 := by
    intro a ha h
    apply hz
    have h1 : a * z = 1 := (sub_eq_zero.mp h).symm
    have h2 : (a * z) ^ N = 1 := by rw [h1, one_pow]
    rw [mul_pow, ha] at h2
    linear_combination -h2
  have hterm : ∀ k ∈ range M, (1 + z ^ N) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))
      = ∑ j ∈ range N, z ^ j * u (q ^ (2 * k + 1)) ((q ^ (2 * k + 1))⁻¹) j := by
    intro k hk
    exact termC N _ _ z (hab k) (haN k) (hbN k) (hd k hk) (hne _ (haN k)) (hne _ (hbN k))
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinner : ∀ j ∈ range N, ∑ k ∈ range M, z ^ j * u (q ^ (2 * k + 1)) ((q ^ (2 * k + 1))⁻¹) j
      = (M : ℂ) * (if Even j then z ^ j else 0) := by
    intro j hj
    rw [← Finset.mul_sum, sumB N M hNM q hqN hq j (Finset.mem_range.mp hj)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc, one_div, inv_mul_cancel₀ hMne,
    one_mul, hNM, even_sum]

end Fab4X

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hNM : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  constructor
  · have hqN : Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1)) ^ (2 ^ (m + 1)) = -1 := by
      rw [← Complex.exp_nat_mul]
      have : ((2 ^ (m + 1) : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ (m + 1)) = Real.pi * Complex.I := by
        push_cast
        field_simp
      rw [this, Complex.exp_pi_mul_I]
    have hq : ∀ s, 0 < s → s < 2 ^ (m + 1) →
        Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1)) ^ (2 * s) ≠ 1 := by
      intro s hs0 hsN h
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
      obtain ⟨t, ht⟩ := h
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : ((s : ℤ) : ℂ) = ((t * 2 ^ (m + 1) : ℤ) : ℂ) := by
        push_cast
        have h3 : ((2 * s : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ (m + 1))
            = (2 * Real.pi * Complex.I) * (s / 2 ^ (m + 1)) := by
          push_cast
          ring
        rw [h3] at ht
        have h4 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
        have h5 : (s : ℂ) / 2 ^ (m + 1) = t := by
          apply mul_left_cancel₀ h4
          rw [ht]
          ring
        rw [div_eq_iff (pow_ne_zero _ two_ne_zero)] at h5
        exact h5
      have h6 : (s : ℤ) = t * 2 ^ (m + 1) := by exact_mod_cast h2
      have hs1 : (0 : ℤ) < s := by exact_mod_cast hs0
      have hs2 : (s : ℤ) < 2 ^ (m + 1) := by exact_mod_cast hsN
      have hpos : (0 : ℤ) < 2 ^ (m + 1) := by positivity
      have ht1 : 0 < t := by
        by_contra hneg
        push_neg at hneg
        nlinarith
      nlinarith
    have hgen := Fab4X.gen (2 ^ (m + 1)) (2 ^ m) hNM (by positivity)
      (Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1))) z hqN hq hz
    simp only [Nat.add_sub_cancel]
    push_cast at hgen
    exact hgen
  · intro hz2
    simp only [Nat.add_sub_cancel]
    have h1 : z ^ (2 ^ (m + 1)) = (z ^ 2) ^ (2 ^ m) := by
      rw [← pow_mul, hNM]
    have h2 : ∑ j ∈ Finset.range (2 ^ m), z ^ (2 * j) = ∑ j ∈ Finset.range (2 ^ m), (z ^ 2) ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_mul]
    rw [h2, geom_sum_eq hz2, h1]
    rw [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm hz2)) (sub_ne_zero.mpr hz2)]
    ring
