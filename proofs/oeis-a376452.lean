import OMAStatements.S_oeis_a376452

/-!
# Disproof of OEIS A376452

Counterexample: the consecutive terms of `b` (A376453) at `104080799` and `104080805` have
difference `6 ∉ {2, 3, 4, 5}`.
-/

namespace A376452Disproof

open OMA.S_oeis_a376452

private lemma q_mono {a b : ℕ} (h : a ≤ b) : q a ≤ q b := by
  unfold q
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)

private lemma digits_getLastD_succ (k r : ℕ) :
    (digits (k + 2) r).getLastD 0 = (digits (k + 1) (r % q (k + 1))).getLastD 0 := by
  simp [digits]

private lemma digits_getLastD_zero (k : ℕ) :
    (digits (k + 1) 0).getLastD 0 = 0 := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits_getLastD_succ, Nat.zero_mod]
    exact ih

private lemma digits_getLastD_skip {m d r : ℕ} (hr : r < q (m + 1)) :
    (digits (m + 1 + d) r).getLastD 0 = (digits (m + 1) r).getLastD 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show m + 1 + (d + 1) = (m + d) + 2 by omega, digits_getLastD_succ,
      Nat.mod_eq_of_lt (hr.trans_le (q_mono (by omega))), Nat.add_right_comm m d 1]
    exact ih

private lemma digits_getLastD_step {k b r : ℕ} (hk : 1 ≤ k) (hb : k + 1 ≤ b)
    (hr : r < q (k + 1)) :
    (digits b r).getLastD 0 = (digits k (r % q k)).getLastD 0 := by
  rw [show b = (k + 1) + (b - (k + 1)) by omega, digits_getLastD_skip hr]
  cases k with
  | zero => omega
  | succ k' => exact digits_getLastD_succ k' r

private lemma st {k b r s : ℕ} (hk : 1 ≤ k) (hb : k + 1 ≤ b) (hr : r < q (k + 1)) (hs : r % q k = s) :
    (digits b r).getLastD 0 = (digits k s).getLastD 0 := hs ▸ digits_getLastD_step hk hb hr

private lemma lastDigit_104080799 : lastDigit 104080799 = 1 := by
  unfold lastDigit
  rw [st (k := 20401) (s := 10197) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 199) (s := 97) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 17) (s := 7) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 3) (s := 1) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [show (3 : ℕ) = 0 + 1 + 2 by rfl, digits_getLastD_skip (m := 0) (by norm_num [q])]
  simp [digits, q]

private lemma lastDigit_104080800 : lastDigit 104080800 = 0 := by
  unfold lastDigit
  rw [st (k := 20401) (s := 10198) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 199) (s := 98) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 17) (s := 8) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 3) (s := 2) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 1) (s := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_getLastD_zero 0

private lemma lastDigit_104080801 : lastDigit 104080801 = 0 := by
  unfold lastDigit
  rw [st (k := 20401) (s := 10199) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 199) (s := 99) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 17) (s := 9) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 4) (s := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_getLastD_zero 3

private lemma lastDigit_104080802 : lastDigit 104080802 = 0 := by
  unfold lastDigit
  rw [st (k := 20401) (s := 10200) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 199) (s := 100) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 18) (s := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_getLastD_zero 17

private lemma lastDigit_104080803 : lastDigit 104080803 = 0 := by
  unfold lastDigit
  rw [st (k := 20401) (s := 10201) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [st (k := 200) (s := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_getLastD_zero 199

private lemma lastDigit_104080804 : lastDigit 104080804 = 0 := by
  unfold lastDigit
  rw [st (k := 20402) (s := 0) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  exact digits_getLastD_zero 20401

private lemma lastDigit_104080805 : lastDigit 104080805 = 1 := by
  unfold lastDigit
  rw [st (k := 20402) (s := 1) (by omega) (by omega) (by norm_num [q]) (by norm_num [q])]
  rw [show (20402 : ℕ) = 0 + 1 + 20401 by rfl, digits_getLastD_skip (m := 0) (by norm_num [q])]
  simp [digits, q]

private lemma exists_gap_six :
    ∃ n : ℕ, 1 ≤ n ∧ (b (n + 1) : ℤ) - (b n : ℤ) = 6 := by
  let p : ℕ → Prop := fun m => lastDigit m ≠ 0
  let k : ℕ := Nat.count p 104080799
  have hb1 : b (k + 1) = 104080799 := by
    rw [b, Nat.add_sub_cancel]
    exact Nat.nth_count (by simp [lastDigit_104080799])
  have z : ∀ j ≤ 4, lastDigit (104080800 + j) = 0 := fun j hj => by
    interval_cases j <;> simp [lastDigit_104080800, lastDigit_104080801, lastDigit_104080802, lastDigit_104080803, lastDigit_104080804]
  have hc : ∀ j ≤ 5, Nat.count p (104080800 + j) = k + 1 := fun j hj => by
    induction j with
    | zero =>
      change Nat.count p (104080799 + 1) = k + 1
      rw [Nat.count_succ, if_pos (by simp [p, lastDigit_104080799])]
    | succ j ih => rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), if_neg (by simp [p, z j (by omega)])]
  have hc5 : Nat.count p 104080805 = k + 1 := hc 5 le_rfl
  have hb2 : b (k + 2) = 104080805 := by
    rw [b, show k + 2 - 1 = k + 1 by omega, ← hc5]
    exact Nat.nth_count (by simp [lastDigit_104080805])
  refine ⟨k + 1, by omega, ?_⟩
  rw [hb1, hb2]
  norm_num

end A376452Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376452.main) := by
  intro h
  obtain ⟨n, hn, hgap⟩ := A376452Disproof.exists_gap_six
  have h6 : (6 : ℤ) ∈ ({2, 3, 4, 5} : Set ℤ) := by
    rw [← h]
    exact ⟨n, hn, hgap.symm⟩
  simp at h6
