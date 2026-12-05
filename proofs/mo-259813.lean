import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB U w
  have hUU : (↑U : Matrix n n ℝ) * (star (↑U : Matrix n n ℝ)) = 1 := Unitary.coe_mul_star_self U
  have hUU' : (star (↑U : Matrix n n ℝ)) * (↑U : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self U
  set N : Matrix n n ℝ := (star (↑U : Matrix n n ℝ)) * A * (↑U : Matrix n n ℝ) with hN
  have hwN : ∀ i, w i = N i i / A.trace := by
    intro i
    simp only [w, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, hN]
  have hinj : Function.Injective (↑U : Matrix n n ℝ).mulVec := by
    intro x y h
    have := congrArg (fun v => (star (↑U : Matrix n n ℝ)) *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, hUU'] using this
  have hNpd : N.PosDef := by
    have := hA.conjTranspose_mul_mul_same hinj
    rw [hN, Matrix.star_eq_conjTranspose]
    exact this
  have htrA : 0 < A.trace := hA.trace_pos
  have hNtr : N.trace = A.trace := by
    simp only [hN]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hspec : B = (↑U : Matrix n n ℝ) * diagonal (hB.isHermitian.eigenvalues) * (star (↑U : Matrix n n ℝ)) := by
    have := hB.isHermitian.spectral_theorem
    simpa using this
  have htr : (A * B).trace = ∑ i, N i i * hB.isHermitian.eigenvalues i := by
    have h1 : (A * B).trace = (N * diagonal (hB.isHermitian.eigenvalues)).trace := by
      refine (congrArg (fun X => (A * X).trace) hspec).trans ?_
      simp only [hN]
      have : A * ((↑U : Matrix n n ℝ) * diagonal (hB.isHermitian.eigenvalues) * star (↑U : Matrix n n ℝ))
          = (A * (↑U : Matrix n n ℝ) * diagonal (hB.isHermitian.eigenvalues)) * star (↑U : Matrix n n ℝ) := by
        simp [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm]
      congr 1
      simp [Matrix.mul_assoc]
    rw [h1]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hpos : 0 < (A * B).trace := by
    rw [htr]
    apply Finset.sum_pos
    · intro i _
      exact mul_pos hNpd.diag_pos (hB.eigenvalues_pos i)
    · exact Finset.univ_nonempty
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · rw [hwN]; exact div_pos hNpd.diag_pos htrA
  · simp only [hwN]
    rw [← Finset.sum_div]
    have : ∑ i, N i i = A.trace := hNtr
    rw [this, div_self htrA.ne']
  · simp only [hwN]
    rw [htr, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · refine ⟨((A * B).trace / A.trace) • (1 : Matrix n n ℝ), ?_, ?_, ?_⟩
    · have hc : 0 < (A * B).trace / A.trace := div_pos hpos htrA
      have := (Matrix.PosDef.one (n := n) (R := ℝ)).smul hc
      simpa using this
    · simp [Matrix.mul_smul, Matrix.smul_mul]
    · simp [Matrix.mul_smul, Matrix.trace_smul, htrA.ne']
