import OMAStatements.S_mo_105711
import Mathlib

open Matrix

universe u

theorem OMA.aux (K : Type u) [Field K] (n : ℕ) :
    ∃! F : Matrix (Fin n) (Fin n) K → K,
    (∀ d : Fin n → K, F (diagonal d) = ∏ i, d i) ∧
    ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A := by
  have key : ∀ F : Matrix (Fin n) (Fin n) K → K,
      ((∀ d : Fin n → K, F (diagonal d) = ∏ i, d i) ∧
      ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A) →
      ∀ (L L' : List (TransvectionStruct (Fin n) K)) (D : Fin n → K),
        F ((L.map TransvectionStruct.toMatrix).prod * diagonal D
          * (L'.map TransvectionStruct.toMatrix).prod) = ∏ i, D i := by
    rintro F ⟨hd, ht⟩ L L' D
    have hL : ∀ (L : List (TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K),
        F ((L.map TransvectionStruct.toMatrix).prod * A) = F A := by
      intro L
      induction L with
      | nil => intro A; simp
      | cons t L ih =>
        intro A
        rw [List.map_cons, List.prod_cons, mul_assoc, (ht t _).1, ih]
    have hR : ∀ (L : List (TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K),
        F (A * (L.map TransvectionStruct.toMatrix).prod) = F A := by
      intro L
      induction L with
      | nil => intro A; simp
      | cons t L ih =>
        intro A
        rw [List.map_cons, List.prod_cons, ← mul_assoc, ih, (ht t _).2]
    rw [hR, hL, hd]
  have hdet : (∀ d : Fin n → K, det (diagonal d) = ∏ i, d i) ∧
      ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
        det (t.toMatrix * A) = det A ∧ det (A * t.toMatrix) = det A :=
    ⟨fun d => det_diagonal, fun t A => ⟨by rw [det_mul, t.det, one_mul],
      by rw [det_mul, t.det, mul_one]⟩⟩
  refine ⟨det, hdet, ?_⟩
  intro F hF
  funext M
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  rw [h, key F hF, key det hdet]

theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  exact OMA.aux K n
