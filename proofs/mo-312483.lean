import OMAStatements.S_mo_312483
import Mathlib

open Matrix OMA.S_mo_312483

lemma castvm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℤ) (i : Fin d) :
    ((fun k => (y k : ℝ)) ᵥ* realMatrix A) i = (((y ᵥ* A) i : ℤ) : ℝ) := by
  simp [Matrix.vecMul, dotProduct, realMatrix]

lemma dual_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (y : Fin d → ℤ) :
    dualLattice A y ↔ ∀ i, 0 ≤ (y ᵥ* A) i := by
  constructor
  · intro h i
    have h1 := h (Pi.single i 1) (fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_apply, hk])
    rw [Matrix.dotProduct_mulVec, dotProduct_single, castvm, mul_one] at h1
    exact_mod_cast h1
  · intro h x hx
    rw [Matrix.dotProduct_mulVec]
    apply Finset.sum_nonneg
    intro i _
    rw [castvm]
    exact mul_nonneg (by exact_mod_cast h i) (hx i)

lemma vecMul_eq_sum_rows {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (c : Fin d → ℤ) :
    c ᵥ* B = ∑ j, c j • (fun i => B j i) := by
  ext i
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem OMA.solution : type_of% @OMA.S_mo_312483.main := by
  intro d A B hAB hBA
  refine ⟨fun j i => B j i, fun i => ∑ k, A i k, ?_, ?_⟩
  · intro j
    constructor
    · rw [dual_iff]
      intro i
      have : ((fun i => B j i) ᵥ* A) i = (B * A) j i := by
        simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
      rw [this, hBA, Matrix.one_apply]
      split_ifs <;> simp
    · have h1 : ∀ k, ∑ i, A i k * B j i = (1 : Matrix (Fin d) (Fin d) ℤ) j k := by
        intro k
        rw [← hBA, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [h1, Matrix.one_apply]
  · intro y
    rw [dual_iff]
    constructor
    · intro h
      refine ⟨fun j => ((y ᵥ* A) j).toNat, ?_⟩
      have h2 : (fun j => (((y ᵥ* A) j).toNat : ℤ)) = y ᵥ* A := by
        ext j
        exact Int.toNat_of_nonneg (h j)
      have h3 := vecMul_eq_sum_rows B (fun j => (((y ᵥ* A) j).toNat : ℤ))
      rw [← h3, h2, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
    · rintro ⟨c, rfl⟩ i
      rw [← vecMul_eq_sum_rows B (fun j => (c j : ℤ)), Matrix.vecMul_vecMul, hBA, Matrix.vecMul_one]
      exact Int.natCast_nonneg _
