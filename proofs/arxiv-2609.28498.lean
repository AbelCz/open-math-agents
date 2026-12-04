import OMAStatements.S_arxiv_2609_28498
import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2609_28498

private lemma det_scale (v0 v1 v2 v3 : Coord) (r ρ : ℝ) :
    (Matrix.of ![v0, r • v1, (-1 : ℝ) • v2, (-ρ) • v3]).det =
      r * ρ * (Matrix.of ![v0, v1, v2, v3]).det := by
  have e : Matrix.of ![v0, r • v1, (-1 : ℝ) • v2, (-ρ) • v3] =
      Matrix.updateRow (Matrix.updateRow (Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1
        (r • v1)) 2 ((-1 : ℝ) • v2)) 3 ((-ρ) • v3) := by
    ext i j
    fin_cases i <;> simp [Matrix.updateRow_apply]
  have e1 : Matrix.updateRow (Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1 v1) 2 v2 =
      Matrix.of ![v0, v1, v2, v3] := by
    ext i j
    fin_cases i <;> simp [Matrix.updateRow_apply]
  have e2 : Matrix.updateRow (Matrix.updateRow (Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1
        (r • v1)) 2 ((-1 : ℝ) • v2)) 3 v3 =
      Matrix.updateRow (Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1
        (r • v1)) 2 ((-1 : ℝ) • v2) := by
    ext i j
    fin_cases i <;> simp [Matrix.updateRow_apply]
  have e3 : Matrix.updateRow (Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1
        (r • v1)) 2 v2 = Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1 (r • v1) := by
    ext i j
    fin_cases i <;> simp [Matrix.updateRow_apply]
  have e4 : Matrix.updateRow (Matrix.of ![v0, v1, v2, v3]) 1 v1 = Matrix.of ![v0, v1, v2, v3] := by
    ext i j
    fin_cases i <;> simp [Matrix.updateRow_apply]
  rw [e, Matrix.det_updateRow_smul, e2, Matrix.det_updateRow_smul, e3, Matrix.det_updateRow_smul,
    e4]
  ring

end OMA.S_arxiv_2609_28498

open OMA.S_arxiv_2609_28498 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  set p0 : Coord := ![r, s, ρ, a] with hp0
  have h0 : HasFDerivAt (fun p : Coord => p 0) (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ) p0 :=
    hasFDerivAt_apply 0 p0
  have h1 : HasFDerivAt (fun p : Coord => p 1) (ContinuousLinearMap.proj 1 : Coord →L[ℝ] ℝ) p0 :=
    hasFDerivAt_apply 1 p0
  have h2 : HasFDerivAt (fun p : Coord => p 2) (ContinuousLinearMap.proj 2 : Coord →L[ℝ] ℝ) p0 :=
    hasFDerivAt_apply 2 p0
  have h3 : HasFDerivAt (fun p : Coord => p 3) (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ) p0 :=
    hasFDerivAt_apply 3 p0
  have hs : p0 1 = s := rfl
  have ha : p0 3 = a := rfl
  have hx' : HasFDerivAt (fun p : Coord => x (p 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t).comp
        (ContinuousLinearMap.proj 1 : Coord →L[ℝ] ℝ)) p0 := by
    have hxs : HasFDerivAt x (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t) (p0 1) := by
      rw [hs]; exact hx.hasFDerivAt
    exact hxs.comp p0 h1
  have hy' : HasFDerivAt (fun p : Coord => y (p 3))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp
        (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ)) p0 := by
    have hya : HasFDerivAt y (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u) (p0 3) := by
      rw [ha]; exact hy.hasFDerivAt
    exact hya.comp p0 h3
  have F := (h0.smul hx').sub (h2.smul hy')
  have F' : fderiv ℝ (fun p : Coord => p 0 • x (p 1) - p 2 • y (p 3)) p0 = _ := F.fderiv
  unfold jacobian
  rw [F']
  have hM : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)))
      ((p0 0 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) t).comp
          (ContinuousLinearMap.proj 1 : Coord →L[ℝ] ℝ) +
        (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ).smulRight (x (p0 1)) -
        (p0 2 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp
          (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ) +
        (ContinuousLinearMap.proj 2 : Coord →L[ℝ] ℝ).smulRight (y (p0 3)))).toLinearMap) =
      (Matrix.of ![x s, r • t, (-1 : ℝ) • y a, (-ρ) • u]).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j <;> simp [hp0, Pi.single_apply]
  rw [hM, Matrix.det_transpose, det_scale, abs_mul, abs_of_pos (mul_pos hr hρ)]
