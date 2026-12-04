import OMAStatements.S_mo_268475
import Mathlib

open OMA.S_mo_268475 in
theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun φ : (Fin 3 → k) →ₗ[k] k => φ (Pi.single 1 1)) h
    simp at this
  · intro g f f' h
    have h2 : (2 : k) = 0 := by
      have := CharP.cast_eq_zero k 2
      exact_mod_cast this
    have hdet : (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1
        - (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.det_coe
    have h10 := h ![1, 0]
    have h01 := h ![0, 1]
    have h11 := h ![1, 1]
    simp [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply] at h10 h01 h11
    show f' 1 = f 1
    set a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
    set b := (g : Matrix (Fin 2) (Fin 2) k) 0 1
    set c := (g : Matrix (Fin 2) (Fin 2) k) 1 0
    set d := (g : Matrix (Fin 2) (Fin 2) k) 1 1
    linear_combination h11 - h10 - h01 + f 1 * hdet + (f 0 * a * c + f 2 * b * d + f 1 * b * c) * h2
