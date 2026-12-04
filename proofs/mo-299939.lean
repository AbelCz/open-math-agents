import OMAStatements.S_mo_299939
import Mathlib

namespace Fab3

theorem unit_row {n : ℕ} (f : Fin n → ℤ) (h : ∑ j, f j * f j = 1) :
    ∃ j, (f j = 1 ∨ f j = -1) ∧ ∀ k, k ≠ j → f k = 0 := by
  have hex : ∃ j, f j ≠ 0 := by
    by_contra hc
    push_neg at hc
    simp [hc] at h
  obtain ⟨j, hj⟩ := hex
  have hsplit : f j * f j + ∑ k ∈ Finset.univ.erase j, f k * f k = 1 := by
    rw [← h]
    exact Finset.add_sum_erase Finset.univ (fun j => f j * f j) (Finset.mem_univ j)
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase j, f k * f k :=
    Finset.sum_nonneg (fun k _ => mul_self_nonneg (f k))
  have hj1 : 1 ≤ f j * f j := by
    have : 0 < f j * f j := mul_self_pos.mpr hj
    linarith
  have hjj : f j * f j = 1 := by linarith
  have hrest : ∑ k ∈ Finset.univ.erase j, f k * f k = 0 := by linarith
  refine ⟨j, ?_, ?_⟩
  · have : (f j - 1) * (f j + 1) = 0 := by linear_combination hjj
    rcases mul_eq_zero.mp this with h1 | h1
    · left; omega
    · right; omega
  · intro k hk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (f k))).mp hrest k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    exact mul_self_eq_zero.mp this

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro h
    have h' : A.transpose * A = 1 := mul_eq_one_comm.mp h
    have hrow : ∀ i, ∃ j, (A i j = 1 ∨ A i j = -1) ∧ ∀ k, k ≠ j → A i k = 0 := by
      intro i
      apply Fab3.unit_row (fun j => A i j)
      have := congrFun (congrFun h i) i
      simpa [Matrix.mul_apply] using this
    have hcol : ∀ j, ∃ i, (A i j = 1 ∨ A i j = -1) ∧ ∀ k, k ≠ i → A k j = 0 := by
      intro j
      apply Fab3.unit_row (fun i => A i j)
      have := congrFun (congrFun h' j) j
      simpa [Matrix.mul_apply] using this
    choose σ hσ1 hσ2 using hrow
    choose τ hτ1 hτ2 using hcol
    have hne : ∀ i, A i (σ i) ≠ 0 := by
      intro i
      rcases hσ1 i with h1 | h1 <;> rw [h1] <;> norm_num
    have hτσ : ∀ i, τ (σ i) = i := by
      intro i
      by_contra hc
      exact hne i (hτ2 (σ i) i (fun e => hc e.symm))
    have hinj : Function.Injective σ := by
      intro i k hik
      rw [← hτσ i, ← hτσ k, hik]
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj),
      fun i => A i (σ i), hσ1, ?_⟩
    intro i j
    simp only [Equiv.ofBijective_apply]
    split_ifs with hj
    · rw [hj]
    · exact hσ2 i j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hA]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hik : i = k
      · subst hik
        simp only [if_true]
        rcases hε i with h1 | h1 <;> rw [h1] <;> norm_num
      · have : σ i ≠ σ k := fun e => hik (σ.injective e)
        simp [this, hik]
    · intro j _ hj
      simp [hj]
    · intro hni
      exact absurd (Finset.mem_univ _) hni
