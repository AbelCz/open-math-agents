import OMAStatements.S_mo_250304

-- Problem: Conditional distributions of uniformly distributed random orthonormal matrices
-- Upstream: formal-conjectures statements/mo-250304.lean:0 (declaration OMA.S_mo_250304.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc (∑ j : Fin k, ∑ i : Fin k, ‖inner ℝ (u i) (v j)‖ ^ 2)
      ≤ ∑ j : Fin k, ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hu.sum_inner_products_le (v j)
    _ = k := by simp [hv.1]
