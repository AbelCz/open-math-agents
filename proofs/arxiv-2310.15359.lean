import OMAStatements.S_arxiv_2310_15359
import Mathlib

-- Credit: @AbelCz
open OMA.S_arxiv_2310_15359

theorem ite_deriv (P : Prop) [Decidable P] :
    HasDerivAt (fun t : ℝ => if P then t else 0) (if P then 1 else 0) 0 := by
  by_cases h : P
  · simp [h]; exact hasDerivAt_id 0
  · simp [h]; exact hasDerivAt_const _ _

theorem sa_deriv (ν a c : ℝ) (hν : 0 < ν) (f : ℝ → ℝ) (hf : HasDerivAt f c 0) (h0 : f 0 = a) :
    HasDerivAt (fun t => smoothAbs ν (f t)) (c * smoothSlope ν a) 0 := by
  unfold smoothAbs smoothSlope
  have h1 : HasDerivAt (fun t => (f t) ^ 2 + ν ^ 2) (2 * f 0 * c) 0 := by
    simpa using (hf.pow 2).add_const (ν ^ 2)
  have h2 := h1.sqrt (by rw [h0]; positivity)
  rw [h0] at h2
  convert h2 using 1
  have : Real.sqrt (a ^ 2 + ν ^ 2) ≠ 0 := by positivity
  simp only [smoothAbs]
  field_simp

theorem main' : ∀ {R : Type*} [Fintype R] [DecidableEq R]
    (n : ℕ) (ν : ℝ) (hν : 0 < ν) (u : R → ℕ → ℝ) (r₀ : R)
    (k : ℕ) (hk : k ≤ n),
    HasDerivAt
      (fun t ↦ totalVariation n ν (fun r j ↦ u r j + if r = r₀ ∧ j = k then t else 0))
      ((if 0 < k then smoothSlope ν (u r₀ k - u r₀ (k - 1)) else 0) -
        (if k < n then smoothSlope ν (u r₀ (k + 1) - u r₀ k) else 0)) 0 := by
  intro R _ _ n ν hν u r₀ k hk
  unfold totalVariation
  have key : ∀ r : R, ∀ j ∈ Finset.range n,
      HasDerivAt (fun t : ℝ => smoothAbs ν ((u r (j + 1) + if r = r₀ ∧ j + 1 = k then t else 0) -
          (u r j + if r = r₀ ∧ j = k then t else 0)))
        (((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) - (if r = r₀ ∧ j = k then 1 else 0)) *
          smoothSlope ν (u r (j + 1) - u r j)) 0 := by
    intro r j _
    apply sa_deriv ν _ _ hν
    · exact ((ite_deriv (r = r₀ ∧ j + 1 = k)).const_add (u r (j+1))).sub
        ((ite_deriv (r = r₀ ∧ j = k)).const_add (u r j))
    · simp
  have hsum := HasDerivAt.sum (fun r _ => HasDerivAt.sum (key r)) (u := Finset.univ)
  have hfun : (fun t : ℝ => ∑ r, ∑ j ∈ Finset.range n, smoothAbs ν
      ((fun r j => u r j + if r = r₀ ∧ j = k then t else 0) r (j + 1) -
        (fun r j => u r j + if r = r₀ ∧ j = k then t else 0) r j)) =
      ∑ i, ∑ j ∈ Finset.range n, fun t : ℝ => smoothAbs ν
        ((u i (j + 1) + if i = r₀ ∧ j + 1 = k then t else 0) - (u i j + if i = r₀ ∧ j = k then t else 0)) := by
    funext t
    simp [Finset.sum_apply]
  rw [hfun]
  refine HasDerivAt.congr_deriv hsum ?_
  simp only [sub_mul, ite_and, Finset.sum_sub_distrib]
  have hA : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range n, (if j + 1 = k then f j else 0) =
      if 0 < k then f (k - 1) else 0 := by
    intro f
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Finset.sum_ite_eq', Nat.succ_le_iff] ; omega
  have hB : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range n, (if j = k then f j else 0) =
      if k < n then f k else 0 := by
    intro f
    simp [Finset.sum_ite_eq']
  have hC : ∀ (x : R) (g : ℕ → ℝ), ∑ j ∈ Finset.range n, (if x = r₀ then g j else 0) =
      if x = r₀ then ∑ j ∈ Finset.range n, g j else 0 := by
    intro x g; split_ifs <;> simp
  simp only [ite_mul, zero_mul, one_mul, hC, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hA (fun j => smoothSlope ν (u r₀ (j + 1) - u r₀ j))]
  by_cases h0 : 0 < k
  · rw [if_pos h0, if_pos h0, Nat.sub_add_cancel h0]
    simp [Finset.mem_range]
  · simp [h0, Finset.mem_range]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := @main'
