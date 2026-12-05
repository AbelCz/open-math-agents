import OMAStatements.S_mo_159779
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have hc : (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 1 1 (-1)
    let Qi : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fromBlocks ((1/2:ℂ)•1) ((1/2:ℂ)•1) ((1/2:ℂ)•1) (-((1/2:ℂ)•1))
    have h1 : Q * Qi = 1 := by
      simp only [Q, Qi, fromBlocks_multiply, ← fromBlocks_one]
      congr 1 <;> (ext i j; simp [Matrix.one_apply]; try (split_ifs <;> norm_num))
    have h2 : Qi * Q = 1 := by
      simp only [Q, Qi, fromBlocks_multiply, ← fromBlocks_one]
      congr 1 <;> (ext i j; simp [Matrix.one_apply]; try (split_ifs <;> norm_num))
    let U : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ := ⟨Q, Qi, h1, h2⟩
    have h3 : (U : Matrix _ _ ℂ) * fromBlocks A B B A * ((U⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        fromBlocks (A + B) 0 0 (A - B) := by
      show Q * fromBlocks A B B A * Qi = _
      simp only [Q, Qi, fromBlocks_multiply]
      congr 1 <;> (ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply]; try ring)
    rw [← Matrix.charpoly_units_conj U, ← Matrix.coe_units_inv, h3, Matrix.charpoly_fromBlocks_zero₁₂]
  refine ⟨hc, fun μ => ?_⟩
  rw [hc, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
  rfl
