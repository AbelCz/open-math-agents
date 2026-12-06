import OMAStatements.S_mo_429481
import Mathlib
open OMA.S_mo_429481 Matrix

lemma frame_G (x : Fin 3 → ℝ) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    (frame x)ᵀ *ᵥ (frame x *ᵥ v) = (1 + x 2 ^ 2) • v := by
  have hs' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 = 0 := by linarith
  ext i
  fin_cases i <;>
  simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;>
  first
  | linear_combination (x 0 ^ 2 * v 0 + x 1 ^ 2 * v 0 - v 0) * hs
  | linear_combination (x 0 ^ 2 * v 1 + x 1 ^ 2 * v 1 - v 1) * hs
  | linear_combination (v 2) * hs
  | linear_combination (v 3) * hs

lemma frame_tangent (x : Fin 3 → ℝ) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    tangentPair x (frame x *ᵥ v) := by
  unfold tangentPair
  constructor
  · simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (-(x 0 * v 0 - x 1 * v 1)) * hs
  · simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (-(x 1 * v 0 + x 0 * v 1)) * hs

lemma frame_FFt (x : Fin 3 → ℝ) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (w : Fin 6 → ℝ)
    (hw : tangentPair x w) : frame x *ᵥ ((frame x)ᵀ *ᵥ w) = (1 + x 2 ^ 2) • w := by
  obtain ⟨h1, h2⟩ := hw
  have hs' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1 = 0 := by linarith
  ext i
  fin_cases i <;>
  simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail]
  · linear_combination (-(1 + x 2 ^ 2) * x 0) * h1 + (x 0 ^ 2 * w 0 + x 0 * x 1 * w 1 + x 0 * x 2 * w 2 - w 4) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 1) * h1 + (x 0 * x 1 * w 0 + x 1 ^ 2 * w 1 + x 1 * x 2 * w 2 + w 3) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 2) * h1 + (x 0 * x 2 * w 0 + x 1 * x 2 * w 1 + x 2 ^ 2 * w 2 + w 2) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 0) * h2 + (x 0 ^ 2 * w 3 + x 0 * x 1 * w 4 + x 0 * x 2 * w 5 + w 1) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 1) * h2 + (x 0 * x 1 * w 3 + x 1 ^ 2 * w 4 + x 1 * x 2 * w 5 - w 0) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 2) * h2 + (x 0 * x 2 * w 3 + x 1 * x 2 * w 4 + x 2 ^ 2 * w 5 + w 5) * hs

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop
  · intro x hs
    refine ⟨frame_tangent x hs, ?_⟩
    intro w hw
    have hpos : (0:ℝ) < 1 + x 2 ^ 2 := by positivity
    have hne : (1 + x 2 ^ 2) ≠ 0 := hpos.ne'
    have key := frame_FFt x hs w hw
    have hG := frame_G x hs
    refine ⟨(1 + x 2 ^ 2)⁻¹ • (frame x)ᵀ *ᵥ w, ?_, ?_⟩
    · show frame x *ᵥ ((1 + x 2 ^ 2)⁻¹ • (frame x)ᵀ *ᵥ w) = w
      rw [Matrix.mulVec_smul, key, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · intro y hy
      have := hG y
      rw [hy] at this
      have h2 : y = (1 + x 2 ^ 2)⁻¹ • ((1 + x 2 ^ 2) • y) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h2, ← this]
