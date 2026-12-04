import OMAStatements.S_mo_164933
import Mathlib

open OMA.S_mo_164933
open scoped Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hX hS
  have hW : (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold stackedCov
    rw [Matrix.inv_kronecker, inv_one]
  have hXt : (stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    unfold stackedDesign
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hM : (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X = S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hXt, hW]
    unfold stackedDesign
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  have hinv : (S⁻¹ ⊗ₖ (Xᵀ * X))⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    rw [Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv _ hS]
  have hE : ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ * (stackedDesign X)ᵀ
      * (stackedCov (n := n) S)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
    rw [hM, hinv, hXt, hW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_nonsing_inv _ hS]
  constructor
  · intro k j
    change (((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ * (stackedDesign X)ᵀ
      * (stackedCov (n := n) S)⁻¹).mulVec y (k, j) = (((Xᵀ * X)⁻¹ * Xᵀ).mulVec fun i => y (k, i)) j
    rw [hE]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro k j₁ j₂
    change ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ (k, j₁) (k, j₂) = _
    rw [hM, hinv]
    rfl
