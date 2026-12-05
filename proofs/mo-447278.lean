import OMAStatements.S_mo_447278
import Mathlib

open OMA.S_mo_447278 Finset

private def nextRow (n : ℕ) (r : List ℕ) : List ℕ :=
  (List.range (n + 2)).map fun k => match k with
    | 0 => r.getD 0 0
    | k + 1 => (k + 2) * r.getD (k + 1) 0 + (n - k) * r.getD k 0

private def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextRow n (row n)

private lemma row_length (n : ℕ) : (row n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row, nextRow]

private lemma eul_row : ∀ n k, eulerian n k = (row n).getD k 0 := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [eulerian, row]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp [eulerian, row, nextRow, ih]
    | succ k =>
      rw [eulerian, ih, ih]
      by_cases hk : k + 1 < n + 2
      · simp [row, nextRow, hk]
      · have h1 : (row n).getD (k + 1) 0 = 0 := by
          apply List.getD_eq_default
          rw [row_length]; omega
        have h2 : n - k = 0 := by omega
        have h3 : ((row (n+1)).getD (k + 1) 0) = 0 := by
          apply List.getD_eq_default
          rw [row_length]; omega
        rw [h3, h1, h2]; simp

private def ch (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

private def brk (n k : ℕ) : ℕ := ((range (n + 1)).lcm fun j => ch n j) / ch n k

private def SS (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((brk n k * (row n).getD k 0 : ℕ) : ℤ)

private def DD (n : ℕ) : ℕ := (range (n + 1)).lcm fun k => k + 1

private lemma key (n : ℕ) :
    ((∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n + 1)).lcm fun k => k + 1 : ℕ) : ℚ) = ((SS n : ℤ) : ℚ) / ((DD n : ℕ) : ℚ) := by
  have hc : ∀ j ∈ range (n + 1), n.choose j = ch n j := by
    intro j hj
    exact Nat.choose_eq_factorial_div_factorial (by simpa [Nat.lt_succ_iff] using hj)
  have hl : (range (n + 1)).lcm (fun j => n.choose j) = (range (n + 1)).lcm fun j => ch n j :=
    Finset.lcm_congr rfl hc
  have hS : (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ)) = SS n := by
    unfold SS
    apply Finset.sum_congr rfl
    intro k hk
    have : T n k = brk n k * (row n).getD k 0 := by
      unfold T bracket brk
      rw [hl, hc k hk, eul_row]
    rw [this]
  rw [hS]; rfl

private lemma h0 : bernoulli' 0 = (1 : ℚ) := by simp [bernoulli'_zero]

private lemma h1 : bernoulli' 1 = ((1 : ℚ) / 2) := by norm_num [bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four]

private lemma h2 : bernoulli' 2 = ((1 : ℚ) / 6) := by norm_num [bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four]

private lemma h3 : bernoulli' 3 = (0 : ℚ) := by norm_num [bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four]

private lemma h4 : bernoulli' 4 = ((-1 : ℚ) / 30) := by norm_num [bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four]

private lemma h5 : bernoulli' 5 = (0 : ℚ) := by
  have h := sum_bernoulli' 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h6 : bernoulli' 6 = ((1 : ℚ) / 42) := by
  have h := sum_bernoulli' 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h7 : bernoulli' 7 = (0 : ℚ) := by
  have h := sum_bernoulli' 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h8 : bernoulli' 8 = ((-1 : ℚ) / 30) := by
  have h := sum_bernoulli' 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h9 : bernoulli' 9 = (0 : ℚ) := by
  have h := sum_bernoulli' 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h10 : bernoulli' 10 = ((5 : ℚ) / 66) := by
  have h := sum_bernoulli' 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h11 : bernoulli' 11 = (0 : ℚ) := by
  have h := sum_bernoulli' 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h12 : bernoulli' 12 = ((-691 : ℚ) / 2730) := by
  have h := sum_bernoulli' 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h13 : bernoulli' 13 = (0 : ℚ) := by
  have h := sum_bernoulli' 14
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h14 : bernoulli' 14 = ((7 : ℚ) / 6) := by
  have h := sum_bernoulli' 15
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h15 : bernoulli' 15 = (0 : ℚ) := by
  have h := sum_bernoulli' 16
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h16 : bernoulli' 16 = ((-3617 : ℚ) / 510) := by
  have h := sum_bernoulli' 17
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h17 : bernoulli' 17 = (0 : ℚ) := by
  have h := sum_bernoulli' 18
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h18 : bernoulli' 18 = ((43867 : ℚ) / 798) := by
  have h := sum_bernoulli' 19
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h19 : bernoulli' 19 = (0 : ℚ) := by
  have h := sum_bernoulli' 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h20 : bernoulli' 20 = ((-174611 : ℚ) / 330) := by
  have h := sum_bernoulli' 21
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h21 : bernoulli' 21 = (0 : ℚ) := by
  have h := sum_bernoulli' 22
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h22 : bernoulli' 22 = ((854513 : ℚ) / 138) := by
  have h := sum_bernoulli' 23
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h23 : bernoulli' 23 = (0 : ℚ) := by
  have h := sum_bernoulli' 24
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h24 : bernoulli' 24 = ((-236364091 : ℚ) / 2730) := by
  have h := sum_bernoulli' 25
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h25 : bernoulli' 25 = (0 : ℚ) := by
  have h := sum_bernoulli' 26
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h26 : bernoulli' 26 = ((8553103 : ℚ) / 6) := by
  have h := sum_bernoulli' 27
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h27 : bernoulli' 27 = (0 : ℚ) := by
  have h := sum_bernoulli' 28
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h28 : bernoulli' 28 = ((-23749461029 : ℚ) / 870) := by
  have h := sum_bernoulli' 29
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h29 : bernoulli' 29 = (0 : ℚ) := by
  have h := sum_bernoulli' 30
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28] at h
  norm_num [Nat.choose] at h
  linarith

private lemma h30 : bernoulli' 30 = ((8615841276005 : ℚ) / 14322) := by
  have h := sum_bernoulli' 31
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29] at h
  norm_num [Nat.choose] at h
  linarith

private lemma hb (n : ℕ) (hn : n ≤ 30) : bernoulli' n = ((SS n : ℤ) : ℚ) / ((DD n : ℕ) : ℚ) := by
  interval_cases n
  · rw [h0, show SS 0 = (1 : ℤ) from by decide +kernel, show DD 0 = 1 from by decide +kernel]; norm_num
  · rw [h1, show SS 1 = (1 : ℤ) from by decide +kernel, show DD 1 = 2 from by decide +kernel]; norm_num
  · rw [h2, show SS 2 = (1 : ℤ) from by decide +kernel, show DD 2 = 6 from by decide +kernel]; norm_num
  · rw [h3, show SS 3 = (0 : ℤ) from by decide +kernel, show DD 3 = 12 from by decide +kernel]; norm_num
  · rw [h4, show SS 4 = (-2 : ℤ) from by decide +kernel, show DD 4 = 60 from by decide +kernel]; norm_num
  · rw [h5, show SS 5 = (0 : ℤ) from by decide +kernel, show DD 5 = 60 from by decide +kernel]; norm_num
  · rw [h6, show SS 6 = (10 : ℤ) from by decide +kernel, show DD 6 = 420 from by decide +kernel]; norm_num
  · rw [h7, show SS 7 = (0 : ℤ) from by decide +kernel, show DD 7 = 840 from by decide +kernel]; norm_num
  · rw [h8, show SS 8 = (-84 : ℤ) from by decide +kernel, show DD 8 = 2520 from by decide +kernel]; norm_num
  · rw [h9, show SS 9 = (0 : ℤ) from by decide +kernel, show DD 9 = 2520 from by decide +kernel]; norm_num
  · rw [h10, show SS 10 = (2100 : ℤ) from by decide +kernel, show DD 10 = 27720 from by decide +kernel]; norm_num
  · rw [h11, show SS 11 = (0 : ℤ) from by decide +kernel, show DD 11 = 27720 from by decide +kernel]; norm_num
  · rw [h12, show SS 12 = (-91212 : ℤ) from by decide +kernel, show DD 12 = 360360 from by decide +kernel]; norm_num
  · rw [h13, show SS 13 = (0 : ℤ) from by decide +kernel, show DD 13 = 360360 from by decide +kernel]; norm_num
  · rw [h14, show SS 14 = (420420 : ℤ) from by decide +kernel, show DD 14 = 360360 from by decide +kernel]; norm_num
  · rw [h15, show SS 15 = (0 : ℤ) from by decide +kernel, show DD 15 = 720720 from by decide +kernel]; norm_num
  · rw [h16, show SS 16 = (-86894808 : ℤ) from by decide +kernel, show DD 16 = 12252240 from by decide +kernel]; norm_num
  · rw [h17, show SS 17 = (0 : ℤ) from by decide +kernel, show DD 17 = 12252240 from by decide +kernel]; norm_num
  · rw [h18, show SS 18 = (12796881240 : ℤ) from by decide +kernel, show DD 18 = 232792560 from by decide +kernel]; norm_num
  · rw [h19, show SS 19 = (0 : ℤ) from by decide +kernel, show DD 19 = 232792560 from by decide +kernel]; norm_num
  · rw [h20, show SS 20 = (-123176186952 : ℤ) from by decide +kernel, show DD 20 = 232792560 from by decide +kernel]; norm_num
  · rw [h21, show SS 21 = (0 : ℤ) from by decide +kernel, show DD 21 = 232792560 from by decide +kernel]; norm_num
  · rw [h22, show SS 22 = (33154044803880 : ℤ) from by decide +kernel, show DD 22 = 5354228880 from by decide +kernel]; norm_num
  · rw [h23, show SS 23 = (0 : ℤ) from by decide +kernel, show DD 23 = 5354228880 from by decide +kernel]; norm_num
  · rw [h24, show SS 24 = (-2317852458291480 : ℤ) from by decide +kernel, show DD 24 = 26771144400 from by decide +kernel]; norm_num
  · rw [h25, show SS 25 = (0 : ℤ) from by decide +kernel, show DD 25 = 26771144400 from by decide +kernel]; norm_num
  · rw [h26, show SS 26 = (114488177740536600 : ℤ) from by decide +kernel, show DD 26 = 80313433200 from by decide +kernel]; norm_num
  · rw [h27, show SS 27 = (0 : ℤ) from by decide +kernel, show DD 27 = 80313433200 from by decide +kernel]; norm_num
  · rw [h28, show SS 28 = (-63580025062953158760 : ℤ) from by decide +kernel, show DD 28 = 2329089562800 from by decide +kernel]; norm_num
  · rw [h29, show SS 29 = (0 : ℤ) from by decide +kernel, show DD 29 = 2329089562800 from by decide +kernel]; norm_num
  · rw [h30, show SS 30 = (43435207772044760997000 : ℤ) from by decide +kernel, show DD 30 = 72201776446800 from by decide +kernel]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  rw [key, hb n hn]
