import OMAStatements.S_mo_269891
import Mathlib

open Polynomial

lemma son18_tp (n s : ℕ) (hs : s < n) (a : ℂ) (ha : a ^ n = a ^ s + 1) :
    ∀ k, OMA.S_mo_269891.trinomialPower n s hs a k = a ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [OMA.S_mo_269891.trinomialPower]
    by_cases hk : n ≤ k
    · rw [dif_pos hk, ih (k - n + s) (by omega), ih (k - n) (by omega)]
      have : a ^ k = a ^ (k - n) * a ^ n := by rw [← pow_add]; congr 1; omega
      rw [this, ha]; ring
    · rw [dif_neg hk]

lemma son18_deg (n s : ℕ) (hs : s < n) :
    (X ^ n - X ^ s - 1 : ℂ[X]).natDegree = n ∧ (X ^ n - X ^ s - 1 : ℂ[X]).Monic := by
  have e : (X ^ n - X ^ s - 1 : ℂ[X]) = X ^ n - (X ^ s + C 1) := by simp; ring
  have hd : (X ^ s + C 1 : ℂ[X]).natDegree = s := natDegree_X_pow_add_C
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, natDegree_X_pow]; exact hs), natDegree_X_pow]
  · apply monic_X_pow_sub
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [hd]
    exact_mod_cast hs

theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj f g
  obtain ⟨hfd, hfm⟩ := son18_deg n s hs
  obtain ⟨hgd, -⟩ := son18_deg i j hj
  have key := resultant_eq_prod_eval f g i (le_of_eq hgd) (IsAlgClosed.splits f)
  have hfd' : f.natDegree = n := hfd
  rw [hfd', hfm.leadingCoeff, one_pow, one_mul] at key
  rw [key]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have hroot : f.eval a = 0 := (mem_roots'.1 ha).2
  have h1 : a ^ n = a ^ s + 1 := by
    have : a ^ n - a ^ s - 1 = 0 := by simpa [f] using hroot
    linear_combination this
  have h2 : a ^ n = a ^ s + 1 := h1
  rw [son18_tp n s hs a h1 i, son18_tp n s hs a h1 j]
  simp [g]
