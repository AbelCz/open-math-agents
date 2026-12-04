import OMAStatements.S_mo_231738
import Mathlib

open OMA.S_mo_231738 Filter
open scoped Matrix Topology

namespace F2Proj

def v : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

lemma step_fix : step v (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, initial, v, Fin.sum_univ_four, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.one_apply] <;> norm_num

lemma iter_fix (k : ℕ) : (step v)^[k] (initial 2) = initial 2 :=
  Function.iterate_fixed step_fix k

lemma v_inj : Function.Injective v := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> fin_cases b <;> simp [v] at h0 h1 ⊢ <;> norm_num at h0 h1

lemma v_ne (a : Fin 4) : v a ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> simp [v] at h0 h1

lemma v_span : Submodule.span ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • v 0 + x 1 • v 1 := by
    ext i
    fin_cases i <;> simp [v]
  rw [hx]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

lemma v_nonorth : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
  intro h
  have h02 := h (show (0 : Fin 4) ≠ 2 by decide)
  simp [v, dotProduct, Fin.sum_univ_two] at h02

end F2Proj

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  obtain ⟨L, _, hLL, _, hlim⟩ := h 2 4 (by norm_num) (by norm_num) F2Proj.v F2Proj.v_inj
    F2Proj.v_ne F2Proj.v_span F2Proj.v_nonorth
  have hconst : Tendsto (fun k : ℕ => (step F2Proj.v)^[k] (initial 2)) atTop (𝓝 (initial 2)) := by
    simp_rw [F2Proj.iter_fix]
    exact tendsto_const_nhds
  have hL : L = initial 2 := tendsto_nhds_unique hlim hconst
  rw [hL] at hLL
  have h00 := congrFun (congrFun hLL 0) 0
  simp [initial, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply] at h00
