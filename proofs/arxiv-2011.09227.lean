import OMAStatements.S_arxiv_2011_09227
import Mathlib

open OMA.S_arxiv_2011_09227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk hkn x
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hne : a ≠ b := by
      intro h; rw [h] at hab; omega
    have S1 : ∀ v : Fin n → ℝ, ∑ i, v i * alpha a b i = v b - v a := by
      intro v
      simp [alpha, mul_sub, Finset.sum_sub_distrib]
    have S0 : ∑ i, alpha a b i = 0 := by
      simp [alpha, Finset.sum_sub_distrib]
    have hbb : alpha a b b = 1 := by simp [alpha, hne.symm]
    have haa : alpha a b a = -1 := by simp [alpha, hne]
    have ip1 : ∀ v : Fin n → ℝ, ip k v (alpha a b) = v b - v a := by
      intro v
      unfold ip
      rw [S1, S0, mul_zero, add_zero]
    have ip2 : ip k (alpha a b) (alpha a b) = 2 := by
      rw [ip1, hbb, haa]; norm_num
    funext j
    unfold OMA.S_arxiv_2011_09227.refl
    rw [ip1, ip2]
    by_cases hja : j = a
    · subst hja
      rw [haa, Equiv.swap_apply_left]
      ring
    · by_cases hjb : j = b
      · subst hjb
        rw [hbb, Equiv.swap_apply_right]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        simp [alpha, hja, hjb]
  · have S2 : ∀ v : Fin n → ℝ, ∑ i, v i * beta k i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
      intro v
      simp only [beta, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have S0 : ∑ i : Fin n, beta k i = (k : ℝ) := by
      have h1 : ∑ i : Fin n, beta k i = ∑ i ∈ Finset.range n, (if i < k then (1 : ℝ) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0) n]
        rfl
      rw [h1, ← Finset.sum_filter]
      have h2 : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [h2]; simp
    have Sbb : ∑ i : Fin n, beta k i * beta k i = (k : ℝ) := by
      rw [← S0]
      apply Finset.sum_congr rfl
      intro i _
      simp [beta]
    have ip2 : ip k (beta k (n := n)) (beta k) = 2 := by
      unfold ip
      rw [Sbb, S0]
      field_simp
      ring
    have hsplit : ∀ v : Fin n → ℝ, ∑ i, v i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), v i := by
      intro v
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k) v]
      congr 2
      ext i
      simp
    funext j
    unfold OMA.S_arxiv_2011_09227.refl
    rw [ip2]
    unfold ip
    rw [S2, S0]
    by_cases hj : j.val < k
    · rw [if_pos hj]
      have hb : beta k j = 1 := by simp [beta, hj]
      rw [hb, hsplit (fun j => (x j : ℝ))]
      field_simp
      ring
    · rw [if_neg hj]
      have hb : beta k j = 0 := by simp [beta, hj]
      rw [hb, mul_zero, sub_zero]
