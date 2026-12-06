import OMAStatements.S_arxiv_2111_10741

-- Problem: Dilation Operators in Besov Spaces over Local Fields
-- Upstream: formal-conjectures statements/arxiv-2111.10741.lean:0 (declaration OMA.S_arxiv_2111_10741.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hr0 : 0 < ‖π‖ := norm_pos_iff.2 hπ
  have hpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hr0 k
  have : ProperSpace K := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hsmall_nat : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖π‖ ^ n < ε := fun ε hε =>
    exists_pow_lt_of_lt_one hε hsmall
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Filter.hasBasis_iff]
    intro t
    rw [Metric.nhds_basis_closedBall.mem_iff]
    constructor
    · rintro ⟨ε, hε, hsub⟩
      obtain ⟨n, hn⟩ := hsmall_nat ε hε
      refine ⟨(n : ℤ), trivial, ?_⟩
      refine subset_trans ?_ hsub
      unfold OMA.S_arxiv_2111_10741.fractionalBall
      rw [zpow_natCast]
      exact Metric.closedBall_subset_closedBall hn.le
    · rintro ⟨k, -, hk⟩
      exact ⟨‖π‖ ^ k, hpos k, hk⟩
  · intro k
    unfold OMA.S_arxiv_2111_10741.fractionalBall
    apply Metric.closedBall_subset_closedBall
    exact zpow_le_zpow_right_of_le_one₀ hr0 hsmall.le (by omega)
  · intro k
    refine ⟨?_, Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    exact IsUltrametricDist.isOpen_closedBall _ (hpos k).ne'
  · apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ ((one_lt_inv₀ hr0).2 hsmall)
    refine ⟨-(n : ℤ), ?_⟩
    unfold OMA.S_arxiv_2111_10741.fractionalBall
    rw [Metric.mem_closedBall, dist_zero_right, zpow_neg, zpow_natCast, ← inv_pow]
    exact hn.le
  · ext x
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨n, hn⟩ := hsmall_nat ‖x‖ hx'
      have := h (n : ℤ)
      unfold OMA.S_arxiv_2111_10741.fractionalBall at this
      rw [Metric.mem_closedBall, dist_zero_right, zpow_natCast] at this
      linarith
    · rintro rfl k
      unfold OMA.S_arxiv_2111_10741.fractionalBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
      exact (hpos k).le


