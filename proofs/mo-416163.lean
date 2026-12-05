import OMAStatements.S_mo_416163
import Mathlib

open OMA.S_mo_416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨fun g a hg => ?_, ?_⟩
  · rw [Matrix.det_fin_two] at hg
    have k1 : hyper (act1 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act1, Fin.sum_univ_two]; ring
    have k2 : hyper (act2 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act2, Fin.sum_univ_two]; ring
    have k3 : hyper (act3 g a) = (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hyper a := by
      simp only [hyper, act3, Fin.sum_univ_two]; ring
    rw [k1, k2, k3, hg]; simp
  · refine ⟨fun i j k => if i = j ∧ j = k then 1 else 0, fun _ _ _ => 0, ?_⟩
    simp [hyper]
