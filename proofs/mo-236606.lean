import OMAStatements.S_mo_236606

open Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQ1 hQ2 ha hd hl A D U W l
  have hDe : D = d₁ • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ)
      + (d₂ - d₁) • (U * Uᵀ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [D, U, Matrix.fromBlocks, Matrix.mul_apply, Matrix.one_apply, sub_smul,
        Matrix.transpose_apply] <;>
      first | done | (by_cases h : i = j <;> simp [h, eq_comm])
  have hlne : ∀ i, l i ≠ 0 := fun i => by simpa [l] using ‹∀ i, t - d₁ - a i ≠ 0› i
  have hdd : diagonal l * diagonal (fun i => (l i)⁻¹) = (1 : Matrix _ _ ℝ) := by
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    ext i
    simp [hlne i]
  have hQW : Q * W = U := by
    simp only [W]; rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have hWQ : Wᵀ * Qᵀ = Uᵀ := by
    simp only [W]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hQ2,
      Matrix.mul_one]
  have hs : ∀ c : ℝ, Matrix.scalar (OMA.S_mo_236606.Index m r) c
      = c • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) := by
    intro c
    simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hdl : diagonal l = (t - d₁) • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) - diagonal a := by
    rw [Matrix.smul_one_eq_diagonal, ← diagonal_sub]
  have h2 : Q * diagonal l * Qᵀ = (t - d₁) • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) - A := by
    rw [hdl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ2]
  have h1 : Q * diagonal l * (1 - (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W * Wᵀ)) * Qᵀ
        = Q * diagonal l * Qᵀ - (d₂ - d₁) • (Q * (diagonal l * diagonal (fun i => (l i)⁻¹)) * W * (Wᵀ * Qᵀ)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  have key : Matrix.scalar (OMA.S_mo_236606.Index m r) t - (A + D) =
      Q * diagonal l * (1 - (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W * Wᵀ)) * Qᵀ := by
    rw [h1, hdd, hWQ, Matrix.mul_one, hQW, hDe, h2, hs]
    module
  rw [Matrix.eval_charpoly, key, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_diagonal]
  have hdet : Q.det * Qᵀ.det = 1 := by
    rw [← Matrix.det_mul, hQ2, Matrix.det_one]
  have hc : det (1 - (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W * Wᵀ)) =
      det (1 - (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W)) := by
    have e1 : (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W * Wᵀ) =
        ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) * Wᵀ := by
      rw [Matrix.smul_mul, Matrix.mul_assoc]
    have e2 : (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W) =
        Wᵀ * ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) := by
      rw [Matrix.mul_smul, Matrix.mul_assoc]
    rw [e1, e2, Matrix.det_one_sub_mul_comm]
  rw [hc]
  calc Q.det * (∏ i, l i) * det (1 - (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W)) * Qᵀ.det
      = (Q.det * Qᵀ.det) * ((∏ i, l i) * det (1 - (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W))) := by ring
    _ = _ := by rw [hdet, one_mul]
