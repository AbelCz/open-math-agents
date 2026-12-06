import OMAStatements.S_mo_429871

-- Problem: Game of Life, at most two live cells die out in one step
-- Upstream: formal-conjectures statements/mo-429871.lean:0 (declaration OMA.S_mo_429871.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_429871 in
theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x
  unfold IsAliveNext liveNeighbours
  have h1 : (C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1)).card ≤ C.card :=
    Finset.card_filter_le _ _
  by_cases hx : x ∈ C
  · have h2 : (C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1)).card ≤ (C.erase x).card :=
      Finset.card_le_card (fun y hy => by
        simp only [Finset.mem_filter] at hy
        exact Finset.mem_erase.2 ⟨hy.2.1, hy.1⟩)
    rw [Finset.card_erase_of_mem hx] at h2
    simp only [hx, true_and, not_true_eq_false, false_and, or_false]
    omega
  · simp only [hx, false_and, false_or, not_false_eq_true, true_and]
    omega
