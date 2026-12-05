import OMAStatements.S_mo_410566
import Mathlib

open OMA.S_mo_410566 Matrix

lemma son18_top {m : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) (α : ℝ)
    (v1 : Fin m → ℝ) (i : Fin m) :
    ((blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1))) (Sum.inl i) =
      (A11.mulVec v1 + a12) i := by
  simp [blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

lemma son18_bot {m : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) (α : ℝ)
    (v1 : Fin m → ℝ) :
    ((blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1))) (Sum.inr ()) =
      a21 ⬝ᵥ v1 + α := by
  simp [blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  constructor
  · intro h
    funext i
    have := congrFun h (Sum.inl i)
    rw [son18_top] at this
    simpa using this
  · intro h
    haveI : Invertible A11 := A11.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA)
    have hv : v1 = -(⅟A11 *ᵥ a12) := by
      have h2 : A11 *ᵥ v1 = -a12 := eq_neg_of_add_eq_zero_left h
      calc v1 = (⅟A11 * A11) *ᵥ v1 := by simp
        _ = ⅟A11 *ᵥ (A11 *ᵥ v1) := by rw [Matrix.mulVec_mulVec]
        _ = _ := by rw [h2, Matrix.mulVec_neg]
    have hS : α - a21 ⬝ᵥ (⅟A11 *ᵥ a12) = 0 := by
      have := Matrix.det_fromBlocks₁₁ A11 (Matrix.replicateCol Unit a12) (Matrix.replicateRow Unit a21)
        (Matrix.of fun (_ : Unit) (_ : Unit) => α)
      have h3 : (blockA A11 a12 a21 α).det = _ := this
      rw [h3] at hdet
      rcases mul_eq_zero.mp hdet with h4 | h4
      · exact absurd h4 hA
      · rw [Matrix.det_unique] at h4
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.replicateRow, Matrix.replicateCol,
          Matrix.vecMul, Fintype.sum_unique] at h4
        rw [← h4]
        congr 1
        simp only [invOf_eq_nonsing_inv, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    funext s
    rcases s with i | u
    · have := son18_top A11 a12 a21 α v1 i
      rw [this, h]; rfl
    · cases u
      rw [son18_bot, hv, dotProduct_neg]
      simp only [Pi.zero_apply]
      linarith
