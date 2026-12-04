import OMAStatements.S_arxiv_2603_13105

-- Problem: Aromatic and clumped multi-indices: algebraic structure and Hopf embeddings
-- Upstream: formal-conjectures statements/arxiv-2603.13105.lean:0 (declaration OMA.S_arxiv_2603_13105.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  classical
  intro V _ r free hr remaining
  unfold OMA.S_arxiv_2603_13105.removalCoeff
  by_cases h0 : remaining = 0
  · subst h0
    have hle : (0 : V →₀ ℕ) ≤ free := zero_le
    have hs : (free.sum fun _ m => m) = r := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hr.symm
    simp only [hle, if_true, tsub_zero]
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, if_pos hs, Nat.cast_id,
      ← Finsupp.multinomial_of_support_subset (Finset.subset_univ _), Nat.multinomial, hr]
  · rw [if_neg h0]
    split_ifs with hle
    · have hne : ¬ ((free - remaining).sum fun _ m => m) = r := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
        have hlt : ∑ i, (free - remaining) i < ∑ i, free i := by
          apply Finset.sum_lt_sum
          · intro i _
            rw [Finsupp.tsub_apply]
            exact Nat.sub_le _ _
          · refine ⟨v, Finset.mem_univ v, ?_⟩
            rw [Finsupp.tsub_apply]
            have h1 := hle v
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
            omega
        omega
      rw [MvPolynomial.coeff_sum_X_pow_of_fintype, if_neg hne]
      simp
    · rfl
