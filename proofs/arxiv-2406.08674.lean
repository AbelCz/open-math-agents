import OMAStatements.S_arxiv_2406_08674

-- Problem: Gaussian curvature on random planar maps and Liouville quantum gravity
-- Upstream: formal-conjectures statements/arxiv-2406.08674.lean:0 (declaration OMA.S_arxiv_2406_08674.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ E ext
  have hdeg : ∑ v, OMA.S_arxiv_2406_08674.internalDegree E v = 2 * Multiset.card E := by
    unfold OMA.S_arxiv_2406_08674.internalDegree
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), Multiset.card_add,
      Multiset.card_map, Multiset.card_map]
    ring
  have hdegR : (∑ v, (OMA.S_arxiv_2406_08674.internalDegree E v : ℝ)) = 2 * (Multiset.card E : ℝ) := by
    exact_mod_cast hdeg
  rw [← Finset.mul_sum]
  congr 1
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdegR, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring
