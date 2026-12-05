import OMAStatements.S_mo_299562
import Mathlib

-- Proof: both dual operators are computed explicitly and are unique (the grading forces the shape,
-- and [L, Lam] = hdeg fixes the eight free entries); their commutator has entry (1, H^2) = 1/364.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_299562
open OMA.S_mo_299562

/-- The dual Lefschetz operator of `k H - E`, for `k = 2, 3`. -/
noncomputable def lam (k : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 3*k^2/(k^3-1), 3/(k^3-1), 0, 0, 0;
     0, 0, 0, (4*k^3-1)/(k*(k^3-1)), -3*k/(k^3-1), 0;
     0, 0, 0, -3*k/(k^3-1), -(k^3-4)/(k^3-1), 0;
     0, 0, 0, 0, 0, 3*k^2/(k^3-1);
     0, 0, 0, 0, 0, 3/(k^3-1);
     0, 0, 0, 0, 0, 0]

lemma lef_k (k : ℝ) : lef k (-1) = !![0, 0, 0, 0, 0, 0; k, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0;
    0, k, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, 0, 0, k, -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lef, cupH, cupE]

lemma hdeg_eq : hdeg = !![-3, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0;
    0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hdeg]

set_option maxHeartbeats 2000000 in
lemma dual_k {k : ℝ} (hk : k = 2 ∨ k = 3) : IsDual (lef k (-1)) (lam k) := by
  constructor
  · rw [lef_k, hdeg_eq]
    ext i j; rcases hk with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [lam] <;> norm_num
  · ext i j
    simp only [hdeg, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul]
    rcases hk with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [lam] <;> norm_num

/-- The grading forces `Lam` to lower degree by two: its entry `(i, j)` vanishes unless basis
vector `j` has degree two more than basis vector `i`. -/
lemma deg_zero {Lam : Matrix (Fin 6) (Fin 6) ℝ} (h : hdeg * Lam - Lam * hdeg = (-2 : ℝ) • Lam)
    (i j : Fin 6) (hij : (![-3, -1, -1, 1, 1, 3] j : ℝ) ≠ ![-3, -1, -1, 1, 1, 3] i + 2) :
    Lam i j = 0 := by
  have e := congrFun (congrFun h i) j
  simp only [hdeg, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul] at e
  have e2 : ((![-3, -1, -1, 1, 1, 3] i : ℝ) - ![-3, -1, -1, 1, 1, 3] j + 2) * Lam i j = 0 := by
    linear_combination e
  rcases mul_eq_zero.mp e2 with h0 | h0
  · exact absurd (by linarith) hij
  · exact h0

set_option maxHeartbeats 2000000 in
lemma uniq_k {k : ℝ} (hk : k = 2 ∨ k = 3) {Lam : Matrix (Fin 6) (Fin 6) ℝ}
    (h : IsDual (lef k (-1)) Lam) : Lam = lam k := by
  obtain ⟨h1, h2⟩ := h
  rw [lef_k, hdeg_eq] at h1
  have q00 := congrFun (congrFun h1 0) 0
  have q11 := congrFun (congrFun h1 1) 1
  have q12 := congrFun (congrFun h1 1) 2
  have q21 := congrFun (congrFun h1 2) 1
  have q22 := congrFun (congrFun h1 2) 2
  have q33 := congrFun (congrFun h1 3) 3
  have q34 := congrFun (congrFun h1 3) 4
  have q43 := congrFun (congrFun h1 4) 3
  have q44 := congrFun (congrFun h1 4) 4
  have q55 := congrFun (congrFun h1 5) 5
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_succ] at q00 q11 q12 q21 q22 q33 q34 q43 q44 q55
  ext i j
  rcases hk with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp [lam] <;>
    first
    | (refine deg_zero h2 _ _ ?_; simp [Matrix.cons_val] <;> norm_num)
    | linarith

theorem solution : (∃ Lam1, IsDual (lef 2 (-1)) Lam1) ∧ (∃ Lam2, IsDual (lef 3 (-1)) Lam2) ∧
    ∀ Lam1 Lam2, IsDual (lef 2 (-1)) Lam1 → IsDual (lef 3 (-1)) Lam2 →
      Lam1 * Lam2 ≠ Lam2 * Lam1 := by
  refine ⟨⟨_, dual_k (Or.inl rfl)⟩, ⟨_, dual_k (Or.inr rfl)⟩, ?_⟩
  intro Lam1 Lam2 h₁ h₂ h
  rw [uniq_k (Or.inl rfl) h₁, uniq_k (Or.inr rfl) h₂] at h
  have e := congrFun (congrFun h 0) 3
  simp [lam, Matrix.mul_apply, Fin.sum_univ_succ] at e
  norm_num at e

end OMA.P_mo_299562

theorem OMA.solution : type_of% @OMA.S_mo_299562.main := OMA.P_mo_299562.solution
