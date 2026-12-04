import OMAStatements.S_arxiv_2304_13823
import Mathlib

open OMA.S_arxiv_2304_13823 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k inst hk b
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  refine ⟨?_, ?_⟩
  · intro hden
    have h10 : (1 : Fin (n + 2)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have ofNat_val : ∀ r : Fin (n + 2), Fin.ofNat (n + 2) r.val = r := by
      intro r
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt r.isLt]
    have F1 : ∀ r : Fin (n + 2), ((-1 - r : Fin (n + 2)) : ℕ) = n + 1 - r.val := by
      intro r
      rw [Fin.coe_sub, Fin.coe_neg_one]
      have h1 : n + 2 - r.val + (n + 1) = (n + 1 - r.val) + (n + 2) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have Mval : ∀ (j r : Fin (n + 2)), Mloop (n + 2) b (j + 1 + r) j =
        (-1) ^ (n + 1 - r.val) * (∏ t ∈ range r.val, b (j + 1 + Fin.ofNat (n + 2) t)) /
          (∏ t, b t + (-1) ^ (n + 2 - 1)) := by
      intro j r
      have e1 : j - (j + 1 + r) = -1 - r := by abel
      have e2 : j + 1 + r - 1 - j = r := by abel
      unfold Mloop
      rw [e1, e2, F1 r]
    have hsum : ∀ i j : Fin (n + 2), (Aloop (n + 2) b * Mloop (n + 2) b) i j =
        b i * Mloop (n + 2) b i j + Mloop (n + 2) b (i + 1) j := by
      intro i j
      rw [Matrix.mul_apply]
      have hne : i ≠ i + 1 := by
        intro h
        apply h10
        have : (1 : Fin (n + 2)) = (i + 1) - i := by abel
        rw [this, ← h, sub_self]
      rw [Finset.sum_eq_add i (i + 1) hne]
      · simp [Aloop, hne.symm]
      · intro l _ hl
        simp [Aloop, hl.1, hl.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [hsum, Matrix.one_apply]
    obtain ⟨r, rfl⟩ : ∃ r, i = j + 1 + r := ⟨i - 1 - j, by abel⟩
    rw [Mval j r, show j + 1 + r + 1 = j + 1 + (r + 1) by abel, Mval j (r + 1)]
    by_cases hr : r.val = n + 1
    · have hr1 : r + 1 = 0 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one, hr]
        simp
      have hij : j + 1 + r = j := by
        have : j + 1 + r = j + (r + 1) := by abel
        rw [this, hr1, add_zero]
      have hP : b j * ∏ t ∈ range r.val, b (j + 1 + Fin.ofNat (n + 2) t) = ∏ t, b t := by
        have h1 : b j * ∏ t ∈ range r.val, b (j + 1 + Fin.ofNat (n + 2) t) =
            ∏ t ∈ range (r.val + 1), b (j + 1 + Fin.ofNat (n + 2) t) := by
          rw [Finset.prod_range_succ, ofNat_val, hij, mul_comm]
        rw [h1, hr]
        rw [← Fin.prod_univ_eq_prod_range (fun t => b (j + 1 + Fin.ofNat (n + 2) t)) (n + 1 + 1)]
        simp only [ofNat_val]
        exact Equiv.prod_comp (Equiv.addLeft (j + 1)) b
      rw [hr] at hP
      rw [hr1, hij, if_pos rfl]
      simp only [Fin.val_zero, Finset.range_zero, Finset.prod_empty, hr]
      rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - 0 = n + 2 - 1 by omega, pow_zero, one_mul,
        mul_one, ← mul_div_assoc, hP, ← add_div, div_self hden]
    · have hlt : r < Fin.last (n + 1) := by
        rw [Fin.lt_def, Fin.val_last]
        have := r.isLt
        omega
      have hv : (r + 1).val = r.val + 1 := Fin.val_add_one_of_lt hlt
      have hij : j + 1 + r ≠ j := by
        intro h
        have h1 : r + 1 = (j + 1 + r) - j := by abel
        rw [h, sub_self] at h1
        have := congrArg Fin.val h1
        rw [hv] at this
        simp at this
      rw [if_neg hij, hv, Finset.prod_range_succ, ofNat_val,
        show n + 1 - r.val = (n + 1 - (r.val + 1)) + 1 by omega, pow_succ]
      ring
  · intro hb
    have hP : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.2 (fun t _ => hb t)
    have hsum : ∀ i j : Fin (n + 2), (Achain (n + 2) b * Mchain (n + 2) b) i j =
        b i * Mchain (n + 2) b i j +
          (if h : (i : ℕ) + 1 < n + 2 then Mchain (n + 2) b ⟨i + 1, h⟩ j else 0) := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases h : (i : ℕ) + 1 < n + 2
      · have hne : i ≠ ⟨i + 1, h⟩ := by
          intro h'
          have := congrArg Fin.val h'
          simp at this
        rw [dif_pos h, Finset.sum_eq_add i ⟨i + 1, h⟩ hne]
        · simp [Achain, hne.symm]
        · intro l _ hl
          have h1 : l ≠ i := hl.1
          have h2 : (l : ℕ) ≠ i + 1 := fun h' => hl.2 (Fin.ext h')
          simp [Achain, h1, h2]
        · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [dif_neg h, add_zero, Finset.sum_eq_single i]
        · simp [Achain]
        · intro l _ hl
          have h2 : (l : ℕ) ≠ i + 1 := by
            have := l.isLt
            omega
          simp [Achain, hl, h2]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [hsum, Matrix.one_apply]
    rcases lt_trichotomy i j with hij | hij | hij
    · have h : (i : ℕ) + 1 < n + 2 := by
        have := j.isLt
        have : (i : ℕ) < j := hij
        omega
      have hle : (⟨i + 1, h⟩ : Fin (n + 2)) ≤ j := by
        rw [Fin.le_def]; exact hij
      have hF : (Finset.univ.filter (fun t : Fin (n + 2) => t < (⟨i + 1, h⟩ : Fin (n + 2)) ∨ j < t)) =
          insert i (Finset.univ.filter (fun t : Fin (n + 2) => t < i ∨ j < t)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
          Fin.ext_iff]
        omega
      have hni : i ∉ (Finset.univ.filter (fun t : Fin (n + 2) => t < i ∨ j < t)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        have : (i : ℕ) < j := hij
        omega
      rw [dif_pos h, if_neg hij.ne]
      unfold Mchain
      rw [if_pos hij.le, if_pos hle, hF, Finset.prod_insert hni]
      have hi : (i : ℕ) < j := hij
      simp only []
      rw [show (j : ℕ) - i = ((j : ℕ) - (i + 1)) + 1 by omega, pow_succ]
      ring
    · subst hij
      rw [if_pos rfl]
      have h0 : (if h : (i : ℕ) + 1 < n + 2 then Mchain (n + 2) b ⟨i + 1, h⟩ i else 0) = 0 := by
        split_ifs with h
        · unfold Mchain
          rw [if_neg]
          rw [Fin.le_def]
          simp
        · rfl
      rw [h0, add_zero]
      unfold Mchain
      rw [if_pos le_rfl]
      have hF : (Finset.univ.filter (fun t : Fin (n + 2) => t < i ∨ i < t)) = Finset.univ.erase i := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
          Fin.lt_def, ne_eq, Fin.ext_iff]
        omega
      rw [hF, Nat.sub_self, pow_zero, one_mul, ← mul_div_assoc,
        Finset.mul_prod_erase _ _ (Finset.mem_univ i), div_self hP]
    · rw [if_neg hij.ne']
      have h0 : (if h : (i : ℕ) + 1 < n + 2 then Mchain (n + 2) b ⟨i + 1, h⟩ j else 0) = 0 := by
        split_ifs with h
        · unfold Mchain
          rw [if_neg]
          rw [Fin.le_def]
          have : (j : ℕ) < i := hij
          simp
          omega
        · rfl
      rw [h0, add_zero]
      unfold Mchain
      rw [if_neg (not_le.2 hij), mul_zero]
