import OMAStatements.S_mo_392878
import Mathlib

namespace Fab3

open Quaternion in
theorem no_quat (X Y : Matrix (Fin 6) (Fin 6) ℚ) (hX : X * X = -1) (hY : Y * Y = -1)
    (hXY : X * Y + Y * X = 0) : False := by
  let q : QuaternionAlgebra.Basis (Matrix (Fin 6) (Fin 6) ℚ) (-1 : ℚ) 0 (-1) :=
    { i := X, j := Y, k := X * Y
      i_mul_i := by rw [hX]; simp
      j_mul_j := by rw [hY]; simp
      i_mul_j := rfl
      j_mul_i := by rw [zero_smul, zero_sub]; exact eq_neg_of_add_eq_zero_right hXY }
  let f : ℍ[ℚ] →ₐ[ℚ] Module.End ℚ (Fin 6 → ℚ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 6) (Fin 6) ℚ ≃ₐ[ℚ] _).toAlgHom.comp q.liftHom
  letI : Module ℍ[ℚ] (Fin 6 → ℚ) := Module.compHom (Fin 6 → ℚ) f.toRingHom
  haveI : IsScalarTower ℚ ℍ[ℚ] (Fin 6 → ℚ) := ⟨fun r x v => by
    change f (r • x) v = r • f x v
    rw [map_smul]; rfl⟩
  have h := Module.finrank_mul_finrank ℚ ℍ[ℚ] (Fin 6 → ℚ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at h
  omega

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  refine ⟨⟨fun _ => !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0], ?_, ?_, ?_⟩, ?_⟩
  · intro _; beta_reduce; decide +kernel
  · intro _; beta_reduce; decide +kernel
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · rintro m ⟨A, -, h2, h3⟩
    by_contra hm
    have hm2 : 2 ≤ m := by omega
    exact Fab3.no_quat (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (h2 _) (h2 _)
      (h3 _ _ (by simp [Fin.ext_iff]))
