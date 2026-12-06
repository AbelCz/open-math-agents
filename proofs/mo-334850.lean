import OMAStatements.S_mo_334850
import Mathlib

namespace Son334850
open OMA.S_mo_334850

def go : ℕ → ℕ → List ℕ → List ℕ
  | _, prev, [] => [prev]
  | k, prev, x :: xs => (k * x + prev) :: go (k + 1) x xs

def step (p : List ℕ) : List ℕ := go 0 0 p

def tab : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => step (tab n)

lemma go_len (l : List ℕ) : ∀ k prev, (go k prev l).length = l.length + 1 := by
  induction l with
  | nil => intro k prev; rfl
  | cons x xs ih => intro k prev; simp [go, ih]

lemma go_getD (l : List ℕ) : ∀ k prev j, (go k prev l).getD j 0 =
    if j < l.length + 1 then (k + j) * l.getD j 0 + (if j = 0 then prev else l.getD (j - 1) 0)
    else 0 := by
  induction l with
  | nil =>
    intro k prev j
    cases j with
    | zero => simp [go]
    | succ j => simp [go]
  | cons x xs ih =>
    intro k prev j
    cases j with
    | zero => simp [go]
    | succ j =>
      rw [go, List.getD_cons_succ, ih]
      by_cases hj : j < xs.length + 1
      · have : j + 1 < (x :: xs).length + 1 := by simp; omega
        rw [if_pos hj, if_pos this]
        rcases j with _ | i
        · simp
        · simp only [List.getD_cons_succ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
          ring
      · have : ¬ j + 1 < (x :: xs).length + 1 := by simp; omega
        rw [if_neg hj, if_neg this]

lemma tab_len (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, step, go_len, ih]

lemma tab_get (n k : ℕ) : (tab n).getD k 0 = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [tab, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    rw [tab, step, go_getD, tab_len]
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ j =>
      by_cases hj : j + 1 < n + 1 + 1
      · simp only [hj, if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, ih,
          Nat.stirlingSecond_succ_succ, zero_add]
      · simp only [hj, if_false]
        rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]

def alt : ℤ → List ℕ → ℤ
  | _, [] => 0
  | s, x :: xs => s * x + alt (-s) xs

lemma alt_eq (l : List ℕ) : ∀ k : ℕ, alt ((-1) ^ k) l =
    ∑ j ∈ Finset.range l.length, (-1) ^ (k + j) * (l.getD j 0 : ℤ) := by
  induction l with
  | nil => intro k; simp [alt]
  | cons x xs ih =>
    intro k
    rw [alt, show -((-1 : ℤ) ^ k) = (-1) ^ (k + 1) by rw [pow_succ]; ring, ih (k + 1),
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show k + 1 + j = k + (j + 1) by ring]

def cb (n : ℕ) : ℤ := alt 1 (tab n)

lemma Bpm_eq (n : ℕ) : Bpm n = cb n := by
  have := alt_eq (tab n) 0
  simp only [pow_zero, zero_add, tab_len, tab_get] at this
  rw [cb, this]
  rfl

lemma val_eq (x : ℤ) (v : ℕ) (h1 : (2 : ℤ) ^ v ∣ x) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ x) :
    padicValInt 2 x = v := by
  have a1 := (padicValInt_dvd_iff (p := 2) v x).1 h1
  have a2 : ¬ (x = 0 ∨ v + 1 ≤ padicValInt 2 x) := fun h =>
    h2 ((padicValInt_dvd_iff (p := 2) (v + 1) x).2 h)
  have hx : x ≠ 0 := fun h => h2 (h ▸ dvd_zero _)
  rcases a1 with h | h
  · exact absurd h hx
  · by_contra hc
    exact a2 (Or.inr (by omega))

lemma v1 : padicValInt 2 (Bpm 38) = 7 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma v2 : padicValInt 2 (Bpm 62) = 5 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma v3 : padicValInt 2 (Bpm 86) = 6 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma v4 : padicValInt 2 (Bpm 110) = 5 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma v5 : padicValInt 2 (Bpm 134) = 8 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma v6 : padicValInt 2 (Bpm 158) = 5 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma v7 : padicValInt 2 (Bpm 182) = 6 := by
  rw [Bpm_eq]
  exact val_eq _ _ (by decide +kernel) (by decide +kernel)

lemma c1 : Bpm 86 ≡ Bpm 38 + 2 ^ (1 + 5) [ZMOD 2 ^ (1 + 6)] := by
  rw [Bpm_eq, Bpm_eq]
  exact (by decide +kernel : cb 86 ≡ cb 38 + 2 ^ (1 + 5) [ZMOD 2 ^ (1 + 6)])

lemma c2 : Bpm 134 ≡ Bpm 38 + 2 ^ (2 + 5) [ZMOD 2 ^ (2 + 6)] := by
  rw [Bpm_eq, Bpm_eq]
  exact (by decide +kernel : cb 134 ≡ cb 38 + 2 ^ (2 + 5) [ZMOD 2 ^ (2 + 6)])

lemma c3 : Bpm 326 ≡ Bpm 134 + 2 ^ (3 + 5) [ZMOD 2 ^ (3 + 6)] := by
  rw [Bpm_eq, Bpm_eq]
  exact (by decide +kernel : cb 326 ≡ cb 134 + 2 ^ (3 + 5) [ZMOD 2 ^ (3 + 6)])

end Son334850

theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, by decide, ?_, Son334850.c1⟩
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    have : i = 1 := by omega
    exact absurd this hne
  · refine ⟨1, by decide, ?_, Son334850.c2⟩
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    obtain ⟨hi1, hi2⟩ := hi
    norm_num at hi2
    have h1 := Son334850.v1
    interval_cases i <;> simp_all [Son334850.v2, Son334850.v3]
  · refine ⟨5, by decide, ?_, Son334850.c3⟩
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    obtain ⟨hi1, hi2⟩ := hi
    norm_num at hi2
    have h1 := Son334850.v5
    interval_cases i <;> simp_all [Son334850.v1, Son334850.v2, Son334850.v3, Son334850.v4, Son334850.v6, Son334850.v7]
