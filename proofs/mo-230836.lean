import OMAStatements.S_mo_230836
import Mathlib

open OMA.S_mo_230836

lemma son18_map_mul {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  refine ⟨?_, ?_⟩
  · unfold act
    have : (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    simp [this]
  · intro g h
    unfold act
    have hd : ((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).map D =
        (g : Matrix (Fin n) (Fin n) R).map D * (h : Matrix (Fin n) (Fin n) R) +
          (g : Matrix (Fin n) (Fin n) R) * (h : Matrix (Fin n) (Fin n) R).map D := by
      rw [Units.val_mul, son18_map_mul]
    have hh : (h : Matrix (Fin n) (Fin n) R) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul]; simp
    rw [hd]
    simp only [mul_inv_rev, Units.val_mul]
    have key : (g : Matrix (Fin n) (Fin n) R).map D * (h : Matrix (Fin n) (Fin n) R) *
        (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) =
        (g : Matrix (Fin n) (Fin n) R).map D * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h : Matrix (Fin n) (Fin n) R), hh, Matrix.one_mul]
    rw [Matrix.add_mul, key, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    abel
