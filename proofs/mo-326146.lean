import OMAStatements.S_mo_326146
import Mathlib

open OMA.S_mo_326146 in
theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let F : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun i j => monomials (p i) j)
  have hker : LinearMap.ker F ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fin_fun]
    exact hn
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨c, hc0, fun i => ?_⟩
  have h := congrFun (LinearMap.mem_ker.1 hc) i
  simp only [F, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.zero_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
