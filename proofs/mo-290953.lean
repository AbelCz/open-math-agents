import OMAStatements.S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α h0 h1 hr hq hsr hsq i
  refine ⟨fun j => ?_, ?_⟩
  · have := hr j
    have := hq i j
    have : 0 ≤ 1 - α := by linarith
    positivity
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsr, hsq i]
    ring
