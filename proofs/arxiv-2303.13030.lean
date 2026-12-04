import OMAStatements.S_arxiv_2303_13030
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hq hinj hx hY hf
  ext i j
  have h1 := congrArg f (hx i j)
  simp only [map_mul, map_zpow, hq, hf] at h1
  have h2 := hY (fun k => R k i) (fun k => R k j)
  rw [h1] at h2
  have h3 : q' ^ (Λ i j) = q' ^ ((fun k => R k i) ⬝ᵥ (Λ' *ᵥ fun k => R k j)) :=
    mul_right_cancel h2
  have h4 := hinj h3
  rw [h4, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, mulVec, Matrix.transpose_apply]
