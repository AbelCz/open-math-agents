import OMAStatements.S_mo_231738
import Mathlib

-- Problem: On a matrix algorithm involving rank-one projections
-- Upstream: formal-conjectures statements/mo-231738.lean:0 (declaration OMA.S_mo_231738.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Witness n = 2, N = 4, v = e1, e2, e1+e2, e1-e2: the four projections sum to 2 I,
-- so I/2 is a fixed point and the iteration is constant at I/2, which is not idempotent.

open Filter
open scoped Matrix Topology

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  let v : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]
  have hinj : Function.Injective v := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    fin_cases a <;> fin_cases b <;> simp [v] at h0 h1 ⊢ <;> norm_num at h0 h1
  have hne : ∀ a, v a ≠ 0 := by
    intro a ha
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases a <;> simp [v] at h0 h1
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • v 0 + x 1 • v 1 := by
      ext i; fin_cases i <;> simp [v]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hnp : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
    intro hp
    have := hp (show (0 : Fin 4) ≠ 2 by decide)
    simp [v] at this
  obtain ⟨L, -, hLL, -, ht⟩ := h 2 4 (by norm_num) (by norm_num) v hinj hne hspan hnp
  have hfix : OMA.S_mo_231738.step v (OMA.S_mo_231738.initial 2) = OMA.S_mo_231738.initial 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_231738.step, OMA.S_mo_231738.initial, v, Fin.sum_univ_four,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hconst : ∀ k : ℕ, (OMA.S_mo_231738.step v)^[k] (OMA.S_mo_231738.initial 2)
      = OMA.S_mo_231738.initial 2 := fun k => Function.iterate_fixed hfix k
  simp only [hconst] at ht
  have hL : L = OMA.S_mo_231738.initial 2 := tendsto_nhds_unique ht tendsto_const_nhds
  rw [hL] at hLL
  have h00 := congrFun (congrFun hLL 0) 0
  simp [OMA.S_mo_231738.initial, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00
