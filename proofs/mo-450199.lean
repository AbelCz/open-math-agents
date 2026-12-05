import OMAStatements.S_mo_450199

-- Problem: Confusion about proof of $C^0$ bounds for Floer curves on cotangent bundles
-- Upstream: formal-conjectures statements/mo-450199.lean:0 (declaration OMA.S_mo_450199.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro H
  have h := H 1 0 0 2 one_pos le_rfl two_pos 1 ⟨by norm_num, by norm_num⟩
  have e : OMA.S_mo_450199.v 1 0 0 2 = fun s => 1 / 2 * (1 - (s - 1) ^ 2) := by
    funext s; unfold OMA.S_mo_450199.v; ring
  have d1 : deriv (OMA.S_mo_450199.v 1 0 0 2) = fun s => -(s - 1) := by
    funext s
    rw [e]
    have : HasDerivAt (fun s : ℝ => 1 / 2 * (1 - (s - 1) ^ 2)) (1 / 2 * (-(2 * (s - 1) ^ 1 * 1))) s := by
      have := (((hasDerivAt_id s).sub_const 1).pow 2).const_sub 1 |>.const_mul (1 / 2 : ℝ)
      simpa using this
    rw [this.deriv]; ring
  have d2 : deriv (deriv (OMA.S_mo_450199.v 1 0 0 2)) 1 = -1 := by
    rw [d1]
    have : HasDerivAt (fun s : ℝ => -(s - 1)) (-1) 1 := by
      exact ((hasDerivAt_id (1 : ℝ)).sub_const 1).neg
    exact this.deriv
  rw [d2, e] at h
  norm_num at h
