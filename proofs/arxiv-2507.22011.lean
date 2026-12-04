import OMAStatements.S_arxiv_2507_22011
import Mathlib

-- Credit: @AbelCz

section qbin
variable (q : ℝ)

noncomputable def cc (k : ℕ) : ℝ := ∏ r ∈ Finset.range k, (1 - q ^ (r + 1))

noncomputable def uu (z : ℝ) (b : ℕ) : ℝ := (-1) ^ b * q ^ (b.choose 2) * z ^ b / cc q b

noncomputable def AA (z : ℝ) (N b : ℕ) : ℝ := if b ≤ N then uu q z b / cc q (N - b) else 0

variable {q}

lemma cc_zero : cc q 0 = 1 := by simp [cc]

lemma cc_succ (k : ℕ) : cc q (k + 1) = cc q k * (1 - q ^ (k + 1)) := by
  simp [cc, Finset.prod_range_succ]

lemma cc_pos (h0 : 0 < q) (h1 : q < 1) (k : ℕ) : 0 < cc q k :=
  Finset.prod_pos fun r _ => by
    have : q ^ (r + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    linarith

lemma uu_succ (h0 : 0 < q) (h1 : q < 1) (z : ℝ) (b : ℕ) :
    uu q z (b + 1) * (1 - q ^ (b + 1)) = - z * q ^ b * uu q z b := by
  have hc := (cc_pos h0 h1 b).ne'
  have hc1 : (1 - q ^ (b + 1)) ≠ 0 := by
    have : q ^ (b + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    linarith
  have hch : (b + 1).choose 2 = b + b.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  unfold uu
  rw [cc_succ, hch]
  field_simp
  ring


lemma uu_zero (z : ℝ) : uu q z 0 = 1 := by simp [uu, cc_zero]

lemma AA_rec (h0 : 0 < q) (h1 : q < 1) (z : ℝ) (N b : ℕ) :
    (1 - q ^ (N + 1)) * AA q z (N + 1) b =
      AA q z N b - (if b = 0 then 0 else z * q ^ N * AA q z N (b - 1)) := by
  have hc1 : ∀ k : ℕ, (1 - q ^ (k + 1)) ≠ 0 := fun k => by
    have : q ^ (k + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    linarith
  rcases b with _ | b
  · simp only [AA, uu_zero, Nat.zero_le, if_true, Nat.sub_zero, if_pos rfl]
    rw [cc_succ]
    have := (cc_pos h0 h1 N).ne'
    have := hc1 N
    field_simp
    ring
  · by_cases h : b + 1 ≤ N
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      have e1 : b + 1 + m + 1 - (b + 1) = m + 1 := by omega
      have e2 : b + 1 + m - (b + 1) = m := by omega
      have e3 : b + 1 + m - b = m + 1 := by omega
      have hb : b ≤ b + 1 + m := by omega
      have hb1 : b + 1 ≤ b + 1 + m + 1 := by omega
      simp only [AA, if_pos h, if_pos hb, if_pos hb1, e1, e2, e3, Nat.succ_ne_zero, if_false,
        Nat.add_sub_cancel]
      have hs := uu_succ h0 h1 z b
      rw [cc_succ m]
      have := (cc_pos h0 h1 m).ne'
      have := hc1 m
      field_simp
      have hpow : q ^ (b + 1 + m) = q ^ b * q ^ (m + 1) := by ring
      rw [hpow]
      linear_combination (q ^ (m + 1)) * hs
    · by_cases hbn : b = N
      · subst hbn
        simp only [AA, uu_zero, Nat.sub_self, le_refl, if_true, Nat.add_sub_cancel,
          Nat.succ_ne_zero, if_false, show ¬ (b + 1 ≤ b) from by omega, cc_zero, div_one]
        have hs := uu_succ h0 h1 z b
        linear_combination hs
      · have h2 : ¬ (b + 1 ≤ N + 1) := by omega
        have h3 : ¬ (b ≤ N) := by omega
        simp only [AA, h, h2, h3, if_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
        simp

lemma AA_big (z : ℝ) (N : ℕ) : AA q z N (N + 1) = 0 := by simp [AA]

lemma qbin (h0 : 0 < q) (h1 : q < 1) (z : ℝ) (N : ℕ) :
    (∑ b ∈ Finset.range (N + 1), AA q z N b) * cc q N = ∏ r ∈ Finset.range N, (1 - z * q ^ r) := by
  induction N with
  | zero => simp [AA, uu_zero, cc_zero]
  | succ N ih =>
    have hsum : (1 - q ^ (N + 1)) * ∑ b ∈ Finset.range (N + 1 + 1), AA q z (N + 1) b =
        (1 - z * q ^ N) * ∑ b ∈ Finset.range (N + 1), AA q z N b := by
      rw [Finset.mul_sum]
      simp_rw [AA_rec h0 h1 z N]
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun b => if b = 0 then (0:ℝ) else z * q ^ N * AA q z N (b - 1))]
      rw [Finset.sum_range_succ (fun b => AA q z N b) (N + 1), AA_big]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true]
      rw [← Finset.mul_sum]
      ring
    rw [Finset.prod_range_succ, ← ih, cc_succ]
    calc (∑ b ∈ Finset.range (N + 1 + 1), AA q z (N + 1) b) * (cc q N * (1 - q ^ (N + 1)))
        = ((1 - q ^ (N + 1)) * ∑ b ∈ Finset.range (N + 1 + 1), AA q z (N + 1) b) * cc q N := by ring
      _ = _ := by rw [hsum]; ring

end qbin

lemma two_choose (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hch]; push_cast; linarith

lemma exp_eq (a b : ℕ) :
    ((((a : ℤ) - b) ^ 2 + a + b) / 2) = ((a + 1).choose 2 : ℤ) + (b.choose 2 : ℤ) + (1 - a) * b := by
  have h1 := two_choose (a + 1)
  have h2 := two_choose b
  push_cast at h1
  have : ((a : ℤ) - b) ^ 2 + a + b = 2 * (((a + 1).choose 2 : ℤ) + (b.choose 2 : ℤ) + (1 - a) * b) := by
    nlinarith
  rw [this]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

open OMA.S_arxiv_2507_22011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro N q h0 h1
  have hqc : ∀ k, qPoch q k = cc q k := fun _ => rfl
  simp only [hqc]
  have hq0 : q ≠ 0 := h0.ne'
  have hcne : ∀ k, cc q k ≠ 0 := fun k => (cc_pos h0 h1 k).ne'
  -- the inner sums
  have hterm : ∀ a b : ℕ, (-1 : ℝ) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (cc q (N - a) * cc q a * cc q (N - b) * cc q b) =
      ((-1) ^ a * q ^ ((a + 1).choose 2) / (cc q (N - a) * cc q a)) *
        (uu q (q ^ ((1 : ℤ) - a)) b / cc q (N - b)) := by
    intro a b
    rw [exp_eq]
    have hz : (q ^ ((1 : ℤ) - a)) ^ b = q ^ (((1 : ℤ) - a) * b) := by
      rw [← zpow_natCast, ← zpow_mul]
    have hq : q ^ ((((a + 1).choose 2 : ℕ) : ℤ) + ((b.choose 2 : ℕ) : ℤ) + (1 - (a : ℤ)) * b) =
        q ^ ((a + 1).choose 2) * q ^ (b.choose 2) * (q ^ ((1 : ℤ) - a)) ^ b := by
      rw [hz, zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast, zpow_natCast]
    rw [hq]
    unfold uu
    have := hcne (N - a); have := hcne a; have := hcne (N - b); have := hcne b
    rw [pow_add]
    field_simp
  have hinner : ∀ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      uu q (q ^ ((1 : ℤ) - a)) b / cc q (N - b) = if a = 0 then 1 else 0 := by
    intro a ha
    have hq' := qbin h0 h1 (q ^ ((1 : ℤ) - a)) N
    have hs : ∑ b ∈ Finset.range (N + 1), AA q (q ^ ((1 : ℤ) - a)) N b =
        ∑ b ∈ Finset.range (N + 1), uu q (q ^ ((1 : ℤ) - a)) b / cc q (N - b) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have : b ≤ N := by have := Finset.mem_range.1 hb; omega
      simp [AA, this]
    rw [← hs]
    by_cases ha0 : a = 0
    · subst ha0
      rw [if_pos rfl]
      have hp : ∏ r ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - ((0 : ℕ) : ℤ)) * q ^ r) = cc q N := by
        unfold cc
        refine Finset.prod_congr rfl fun r _ => ?_
        simp [pow_succ, mul_comm]
      rw [hp] at hq'
      exact (mul_left_eq_self₀.1 (by simpa using hq')).resolve_right (hcne N)
    · rw [if_neg ha0]
      have haN : a ≤ N := by have := Finset.mem_range.1 ha; omega
      have hp : ∏ r ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - a) * q ^ r) = 0 := by
        apply Finset.prod_eq_zero (i := a - 1) (Finset.mem_range.2 (by omega))
        have : q ^ ((1 : ℤ) - a) * q ^ (a - 1) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hq0]
          have : ((1 : ℤ) - a + ((a - 1 : ℕ) : ℤ)) = 0 := by omega
          rw [this]; simp
        rw [this]; simp
      rw [hp] at hq'
      exact (mul_eq_zero.1 hq').resolve_right (hcne N)
  have hmain : ∀ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (cc q (N - a) * cc q a * cc q (N - b) * cc q b) =
      ((-1) ^ a * q ^ ((a + 1).choose 2) / (cc q (N - a) * cc q a)) * (if a = 0 then 1 else 0) := by
    intro a ha
    simp only [hterm]
    rw [← Finset.mul_sum, hinner a ha]
  rw [Finset.sum_congr rfl hmain, Finset.sum_eq_single 0]
  · simp [cc_zero]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h
