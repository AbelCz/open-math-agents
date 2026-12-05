import OMAStatements.S_arxiv_2103_14106

-- Problem: A Survey on The Eisenbud-Green-Harris Conjecture
-- Upstream: formal-conjectures statements/arxiv-2103.14106.lean:0 (declaration OMA.S_arxiv_2103_14106.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem son16_h (K : Type) [Field K] (n d : ℕ) :
    OMA.S_arxiv_2103_14106.hilbert K n d = (n + d - 1).choose d := by
  unfold OMA.S_arxiv_2103_14106.hilbert
  have h1 : MvPolynomial.homogeneousSubmodule (Fin n) K d =
      MvPolynomial.restrictSupport K {m : Fin n →₀ ℕ | m.degree = d} := by
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]; rfl
  rw [h1, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  have h2 : {m : Fin n →₀ ℕ | m.degree = d} = ↑((Finset.univ : Finset (Fin n)).finsuppAntidiag d) := by
    ext m
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_coe, Finset.mem_finsuppAntidiag]
    constructor
    · intro h
      refine ⟨?_, by intro a _; exact Finset.mem_univ a⟩
      rw [← h, Finsupp.degree]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => by simpa using ha)).symm
    · intro h
      rw [Finsupp.degree, ← h.1]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => by simpa using ha))
  rw [h2, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  rw [son16_h, son16_h]
  refine ⟨rfl, ?_⟩
  congr 1
  omega
