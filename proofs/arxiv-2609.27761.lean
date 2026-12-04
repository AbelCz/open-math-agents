import OMAStatements.S_arxiv_2609_27761

namespace Fab4W
open OMA.S_arxiv_2609_27761

variable {m n : ℕ}

def Tw (T : Matrix (Fin m) (Fin n) ℂ) (X : Square n) (X' : Square m) : Prop := T * X = X' * T

theorem tw_one (T : Matrix (Fin m) (Fin n) ℂ) : Tw T 1 1 := by
  unfold Tw
  rw [Matrix.mul_one, Matrix.one_mul]

theorem tw_add {T : Matrix (Fin m) (Fin n) ℂ} {X Y : Square n} {X' Y' : Square m}
    (h1 : Tw T X X') (h2 : Tw T Y Y') : Tw T (X + Y) (X' + Y') := by
  unfold Tw at *
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]

theorem tw_sub {T : Matrix (Fin m) (Fin n) ℂ} {X Y : Square n} {X' Y' : Square m}
    (h1 : Tw T X X') (h2 : Tw T Y Y') : Tw T (X - Y) (X' - Y') := by
  unfold Tw at *
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]

theorem tw_mul {T : Matrix (Fin m) (Fin n) ℂ} {X Y : Square n} {X' Y' : Square m}
    (h1 : Tw T X X') (h2 : Tw T Y Y') : Tw T (X * Y) (X' * Y') := by
  unfold Tw at *
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

theorem tw_smul {T : Matrix (Fin m) (Fin n) ℂ} {X : Square n} {X' : Square m} (c : ℝ)
    (h1 : Tw T X X') : Tw T (c • X) (c • X') := by
  unfold Tw at *
  rw [Matrix.mul_smul, Matrix.smul_mul, h1]

theorem tw_inv {T : Matrix (Fin m) (Fin n) ℂ} {X : Square n} {X' : Square m}
    (h1 : Tw T X X') (hX : IsUnit X.det) (hX' : IsUnit X'.det) : Tw T X⁻¹ X'⁻¹ := by
  unfold Tw at *
  calc T * X⁻¹ = (X'⁻¹ * X') * T * X⁻¹ := by rw [Matrix.nonsing_inv_mul _ hX', Matrix.one_mul]
    _ = X'⁻¹ * (X' * T) * X⁻¹ := by rw [Matrix.mul_assoc X'⁻¹ X' T]
    _ = X'⁻¹ * (T * X) * X⁻¹ := by rw [h1]
    _ = X'⁻¹ * T * (X * X⁻¹) := by rw [← Matrix.mul_assoc X'⁻¹ T X, Matrix.mul_assoc (X'⁻¹ * T) X X⁻¹]
    _ = X'⁻¹ * T := by rw [Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]

end Fab4W

open Fab4W OMA.S_arxiv_2609_27761 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27761.main := by
  intro m n h A B A' B' T hA hB hml hml' hfl hfl'
  have tA : Tw T A A' := hA
  have tB : Tw T B B' := hB
  have tAB := tw_add tA tB
  have tML : Tw T (midpointLeft h A B) (midpointLeft h A' B') :=
    tw_add (tw_sub (tw_one T) (tw_smul _ tB)) (tw_smul _ (tw_mul tB tAB))
  have tMR : Tw T (midpointRight h A B) (midpointRight h A' B') :=
    tw_add (tw_add (tw_one T) (tw_smul _ tA)) (tw_smul _ (tw_mul tA tAB))
  have tFL : Tw T (finalLeft h A B) (finalLeft h A' B') :=
    tw_add (tw_sub (tw_one T) (tw_smul _ tB)) (tw_smul _ (tw_mul tB tAB))
  have tMid : Tw T (midpoint h A B) (midpoint h A' B') :=
    tw_mul (tw_inv tML hml hml') tMR
  exact tw_mul (tw_inv tFL hfl hfl')
    (tw_add (tw_add (tw_add (tw_one T) (tw_smul _ tA)) (tw_smul _ (tw_mul tA tAB)))
      (tw_smul _ (tw_mul (tw_mul (tw_sub tA tB) tAB) tMid)))
