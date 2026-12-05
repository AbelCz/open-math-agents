import OMAStatements.S_mo_207466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Set.Ioi 0, fun x => x, contDiff_id, rfl, ?_, ?_, ?_⟩
  · intro x _
    simp
  · exact ⟨Real.expOrderIso.toHomeomorph.symm.trans Homeomorph.unitBall⟩
  · rintro ⟨f, K, hK, -, hf⟩
    let x : Set.Ioi (0:ℝ) := ⟨1, by norm_num⟩
    let y : Set.Ioi (0:ℝ) := ⟨2 * K + 1, by show (0:ℝ) < 2 * K + 1; positivity⟩
    have h1 := (hf x y).1
    have h2 : dist (f x) (f y) < 2 := by
      have a := (f x).2
      have b := (f y).2
      rw [Subtype.dist_eq]
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at a b
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have h3 : dist x y = 2 * K := by
      rw [Subtype.dist_eq, Real.dist_eq]
      show |1 - (2 * K + 1)| = 2 * K
      rw [show (1:ℝ) - (2 * K + 1) = -(2 * K) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h3] at h1
    nlinarith
