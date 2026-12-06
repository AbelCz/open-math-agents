import OMAStatements.S_mo_164933

open scoped Matrix Kronecker

namespace OMA.S_mo_164933

lemma son56_E1 {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X = S⁻¹ ⊗ₖ (Xᵀ * X) := by
  unfold stackedDesign stackedCov
  rw [Matrix.inv_kronecker, inv_one, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

lemma son56_cov {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : IsUnit S.det) : glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := by
  unfold glsCov
  simp only
  rw [son56_E1, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv _ hS]

lemma son56_proj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : IsUnit S.det) :
    (glsCov X S) * ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹)
      = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
  rw [son56_cov X S hS]
  unfold stackedDesign stackedCov
  rw [Matrix.inv_kronecker, inv_one, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp [Matrix.mul_nonsing_inv _ hS]

theorem son56_main :
    ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 2 × Fin n → ℝ),
      IsUnit (Xᵀ * X).det →
      IsUnit S.det →
      (∀ (k : Fin 2) (j : Fin p),
        glsEstimate X S y (k, j) = olsEstimate X (fun i => y (k, i)) j) ∧
      (∀ (k : Fin 2) (j₁ j₂ : Fin p),
        glsCov X S (k, j₁) (k, j₂) = S k k * (Xᵀ * X)⁻¹ j₁ j₂) := by
  intro n p X S y hA hS
  constructor
  · intro k j
    have h := son56_proj X S hS
    have e : glsEstimate X S y = (glsCov X S * ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹)).mulVec y := by
      unfold glsEstimate glsCov
      simp only [Matrix.mul_assoc]
    rw [e, h]
    unfold olsEstimate
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]
  · intro k j₁ j₂
    rw [son56_cov X S hS]
    simp [Matrix.kroneckerMap_apply]

end OMA.S_mo_164933

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := OMA.S_mo_164933.son56_main
