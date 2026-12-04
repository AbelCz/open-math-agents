import OMAStatements.S_mo_264074
import Mathlib

namespace Fab3
open Matrix

def V (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, -b; 0, 1, 0; b, 0, a]

def A (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, b; 0, 1, 0; 0, 0, 0]

theorem hV (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) : (V a b)ᵀ * V a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    first | linarith [hab] | ring

theorem hA (a b : ℝ) : A a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) *
    (Matrix.of fun (r : Fin 3) (j : Fin 3) =>
      if r.val = j.val then (![1, 1, 0] : Fin 3 → ℝ) j else 0) * (V a b)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, V, Matrix.mul_apply, Fin.sum_univ_three]

theorem hli (a b : ℝ) (ha : a ≠ 0) (hkn : 2 ≤ 3) :
    LinearIndependent ℝ (fun j : Fin 2 => (A a b).col (Fin.castLE hkn j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp [A, Matrix.col] at h0 h1
  intro i
  fin_cases i
  · exact h0.resolve_right ha
  · exact h1

theorem hspan (a b : ℝ) (ha : a ≠ 0) (hkn : 2 ≤ 3) (j : Fin 3) :
    (A a b).col j ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => (A a b).col (Fin.castLE hkn l)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![(A a b) 0 j / a, (A a b) 1 j], ?_⟩
  ext r
  fin_cases r <;> fin_cases j <;> simp [A, Matrix.col, Fin.sum_univ_two] <;> field_simp

end Fab3

open Fab3 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro h
  obtain ⟨c, hc, hmain⟩ := h 3 3 2 (le_refl 3) (by norm_num) (by norm_num)
  obtain ⟨a, b, ha0, hac, hab⟩ : ∃ a b : ℝ, 0 < a ∧ a < c ∧ a ^ 2 + b ^ 2 = 1 := by
    refine ⟨Real.sin (min c 1 / 2), Real.cos (min c 1 / 2), ?_, ?_, Real.sin_sq_add_cos_sq _⟩
    · apply Real.sin_pos_of_pos_of_lt_pi
      · have := lt_min hc one_pos; linarith
      · have := min_le_right c 1; linarith [Real.pi_gt_three]
    · have h1 : 0 < min c 1 / 2 := by have := lt_min hc one_pos; linarith
      have := Real.sin_lt h1
      have := min_le_left c 1
      linarith
  have hanti : Antitone (![1, 1, 0] : Fin 3 → ℝ) := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;> simp
  obtain ⟨i, hi⟩ := hmain (A a b) 1 (V a b) ![1, 1, 0] (by simp) (hV a b hab) hanti
    (by intro j; fin_cases j <;> simp) (by intro j; fin_cases j <;> simp)
    (hA a b) (hli a b ha0.ne' _) (hspan a b ha0.ne' _)
  fin_cases i
  · have := hi ![0, 1, 0] (by intro j hj; fin_cases j <;> simp at hj ⊢)
    have e1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have e2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    simp [Fin.sum_univ_three, Finset.sum_filter, V] at this
    simp [e1, e2] at this
    nlinarith
  · have := hi ![0, 0, 1] (by intro j hj; fin_cases j <;> simp at hj ⊢)
    simp [Fin.sum_univ_three, Finset.sum_filter, V, Equiv.swap_apply_def, Fin.ext_iff] at this
    nlinarith
