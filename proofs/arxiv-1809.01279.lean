import OMAStatements.S_arxiv_1809_01279

-- Problem: The solutions of $\mathfrak{gl}_{M|N}$ Bethe ansatz equation and rational pseudodifferential operators
-- Upstream: formal-conjectures statements/arxiv-1809.01279.lean:0 (declaration OMA.S_arxiv_1809_01279.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1809_01279 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hij w hw T T' π
  have hne : i ≠ j := by
    intro h; rw [h] at hij; omega
  refine ⟨fun hs => ?_, fun hs => ⟨?_, ?_, ?_⟩⟩
  · funext a
    have : reflectedWeights s i j w a = w a := by
      funext k; simp [reflectedWeights, hs]
    simp only [T', T, this]
  · simp only [T', T, π, weightPolynomial, reflectedWeights, if_neg hs, if_true]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pow_add]
  · simp only [T', T, π, weightPolynomial, reflectedWeights, if_neg hs, if_neg hne.symm, if_true]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add]
    congr 1
    have := hw hs k
    unfold shift
    split_ifs with h
    · omega
    · omega
  · intro a hai haj
    simp only [T', T, weightPolynomial, reflectedWeights, if_neg hs, if_neg hai, if_neg haj]
