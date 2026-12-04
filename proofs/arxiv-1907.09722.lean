import OMAStatements.S_arxiv_1907_09722

-- Problem: An analogue of chromatic bases and $p$-positivity of skew Schur $Q$-functions
-- Upstream: formal-conjectures statements/arxiv-1907.09722.lean:0 (declaration OMA.S_arxiv_1907_09722.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold OMA.S_arxiv_1907_09722.starNearChromatic
  rw [Finset.sum_powerset_apply_card (fun r : ℕ =>
    (MvPolynomial.C ((((-1 : ℚ) ^ r + 1) / 2)) * MvPolynomial.X (r + 1)
      * MvPolynomial.X 1 ^ (m - r) : MvPolynomial ℕ ℚ))]
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with h
  · have e : (((-1 : ℚ) ^ r + 1) / 2) = 1 := by
      rw [h.neg_one_pow]
      norm_num
    rw [e, map_one, one_mul, nsmul_eq_mul, map_natCast, mul_assoc]
  · rw [Nat.not_even_iff_odd] at h
    have e : (((-1 : ℚ) ^ r + 1) / 2) = 0 := by
      rw [h.neg_one_pow]
      norm_num
    rw [e, map_zero, zero_mul, zero_mul, smul_zero]
