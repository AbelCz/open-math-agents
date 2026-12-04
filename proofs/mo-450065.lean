import OMAStatements.S_mo_450065
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  refine ⟨by simp [X], by simp only [X]; norm_num, ?_⟩
  intro t ht
  have hm : max (t - 1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [hm]
  have h0 : X 0 = 1 / 2 := by simp [X]
  refine ⟨h0, ?_⟩
  rw [h0]
  have h := ((hasDerivAt_id t).const_mul (9 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
  have e : X = fun x => 1 / 2 - 9 / 4 * id x := rfl
  rw [e]
  exact h.congr_deriv (by norm_num)
