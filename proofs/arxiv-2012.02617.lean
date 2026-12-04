import OMAStatements.S_arxiv_2012_02617

open OMA.S_arxiv_2012_02617 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c hm hn hrn hrb hc hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · have h1 : prefixSum c k ≤ ∑ j, c j := by
        unfold prefixSum
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
        unfold prefixSum
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        have hjk : ¬ j.val < k := fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        unfold conjugate
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have := hrb i
        omega
      rw [h2, ← hsum]
      exact h1
