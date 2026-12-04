import OMAStatements.S_arxiv_1909_03531

namespace Fab4AH
open Polynomial Matrix OMA.S_arxiv_1909_03531

theorem deriv_det {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R[X]) :
    derivative M.det = ∑ j, (M.updateCol j (fun i => derivative (M i j))).det := by
  rw [Matrix.det_apply']
  simp_rw [Matrix.det_apply']
  rw [Finset.sum_comm, derivative_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_prod_finset, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
  have : ∏ i ∈ Finset.univ.erase j, (M.updateCol j (fun i => derivative (M i j))) (σ i) i =
      ∏ i ∈ Finset.univ.erase j, M (σ i) i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [this]
  ring

variable {S : Type*} [CommRing S] {n : ℕ}

theorem step (x θ : Fin n → S) (a : ℕ) (j : Fin n) :
    ((hookMatrix (fun i => C (x i) + X) (fun i => C (θ i)) a).updateCol j
      (fun i => derivative (hookMatrix (fun i => C (x i) + X) (fun i => C (θ i)) a i j))).det.eval 0 =
    ((hookMatrix x θ a).updateCol j
      (fun i => if j.val = 0 then 0 else (exponent a j.val : S) * x i ^ (exponent a j.val - 1))).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, coe_evalRingHom]
  by_cases hc : c = j
  · subst hc
    simp only [if_true, hookMatrix]
    by_cases h0 : c.val = 0
    · simp [h0]
    · simp [h0, derivative_pow]
  · simp only [if_neg hc, hookMatrix]
    by_cases h0 : c.val = 0
    · simp [h0]
    · simp [h0]

theorem col_zero (x θ : Fin n → S) (a : ℕ) (j : Fin n) (hj : j.val = 0) :
    ((hookMatrix x θ a).updateCol j
      (fun i => if j.val = 0 then 0 else (exponent a j.val : S) * x i ^ (exponent a j.val - 1))).det
      = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [hj]

theorem col_pos (x θ : Fin n → S) (a : ℕ) (j : Fin n) (hj : j.val ≠ 0) :
    ((hookMatrix x θ a).updateCol j
      (fun i => if j.val = 0 then 0 else (exponent a j.val : S) * x i ^ (exponent a j.val - 1))).det
      = (exponent a j.val : S) *
        ((hookMatrix x θ a).updateCol j (fun i => x i ^ (exponent a j.val - 1))).det := by
  rw [← Matrix.det_updateCol_smul]
  congr 1
  congr 1
  funext i
  simp [hj]

theorem col_main (x θ : Fin n → S) (a : ℕ) (j : Fin n) (hj : j.val = a + 1) :
    (hookMatrix x θ a).updateCol j (fun i => x i ^ (exponent a j.val - 1)) =
      hookMatrix x θ (a + 1) := by
  ext i c
  simp only [Matrix.updateCol_apply, hookMatrix]
  by_cases hc : c = j
  · subst hc
    simp [hj, exponent]
  · have hcv : c.val ≠ a + 1 := fun h => hc (Fin.ext (h.trans hj.symm))
    simp only [if_neg hc]
    by_cases h0 : c.val = 0
    · simp [h0]
    · simp only [if_neg h0]
      congr 1
      unfold exponent
      split_ifs <;> omega

theorem col_dup (x θ : Fin n → S) (a : ℕ) (j : Fin n) (h2 : 2 ≤ j.val) (hj : j.val ≠ a + 1) :
    ((hookMatrix x θ a).updateCol j (fun i => x i ^ (exponent a j.val - 1))).det = 0 := by
  have hlt : j.val - 1 < n := by omega
  have hne : (⟨j.val - 1, hlt⟩ : Fin n) ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  apply Matrix.det_zero_of_column_eq hne
  intro k
  rw [Matrix.updateCol_ne hne, Matrix.updateCol_self]
  simp only [hookMatrix]
  have h0 : j.val - 1 ≠ 0 := by omega
  simp only [if_neg h0]
  congr 1
  unfold exponent
  split_ifs <;> omega

end Fab4AH

open Fab4AH Polynomial Matrix OMA.S_arxiv_1909_03531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  intro n a x θ
  intro M
  rw [deriv_det, eval_finsetSum]
  simp_rw [show ∀ j : Fin n, ((M.updateCol j (fun i => derivative (M i j))).det).eval 0 =
    ((hookMatrix x θ a.val).updateCol j
      (fun i => if j.val = 0 then 0 else
        (exponent a.val j.val : MvPolynomial (Fin n ⊕ Fin n) ℚ) * x i ^ (exponent a.val j.val - 1))).det
    from fun j => step x θ a.val j]
  have hgen : ∀ j : Fin n, j.val ≠ a.val + 1 →
      ((hookMatrix x θ a.val).updateCol j
      (fun i => if j.val = 0 then 0 else
        (exponent a.val j.val : MvPolynomial (Fin n ⊕ Fin n) ℚ) * x i ^ (exponent a.val j.val - 1))).det
        = 0 := by
    intro j hj
    by_cases h0 : j.val = 0
    · exact col_zero x θ a.val j h0
    · rw [col_pos x θ a.val j h0]
      by_cases h1 : j.val = 1
      · have : exponent a.val j.val = 0 := by
          unfold exponent
          split_ifs <;> omega
        rw [this]
        simp
      · rw [col_dup x θ a.val j (by omega) hj, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a.val + 1, h⟩ : Fin n)]
    · rw [col_pos x θ a.val _ (by simp), col_main x θ a.val _ rfl]
      congr 2
      simp [exponent]
    · intro j _ hj
      apply hgen
      intro hv
      exact hj (Fin.ext hv)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · apply Finset.sum_eq_zero
    intro j _
    apply hgen
    have := j.isLt
    omega
