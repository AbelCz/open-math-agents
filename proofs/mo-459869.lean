import OMAStatements.S_mo_459869
import Mathlib

-- Problem: How to sample uniformly over a polytope knowing its vertex presentation?
-- Upstream: formal-conjectures statements/mo-459869.lean:0 (declaration OMA.S_mo_459869.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro u v hu hv huv
    rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · rw [intervalIntegral.integral_div, integral_id]; norm_num
