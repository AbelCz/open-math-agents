import OMAStatements.S_arxiv_1802_08329

-- Problem: Selmer groups of symmetric powers of ordinary modular Galois representations
-- Upstream: formal-conjectures statements/arxiv-1802.08329.lean:0 (declaration OMA.S_arxiv_1802_08329.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  unfold OMA.S_arxiv_1802_08329.fitting
  by_cases h : m ≤ i ∨ n < m
  · rw [if_pos h, if_pos h, Ideal.map_top]
  · rw [if_neg h, if_neg h, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨rows, cols, rfl⟩
      refine ⟨(A.submatrix rows cols).det, ⟨rows, cols, rfl⟩, ?_⟩
      exact RingHom.map_det (Ideal.Quotient.mk I) _
    · rintro ⟨y, ⟨rows, cols, rfl⟩, rfl⟩
      refine ⟨rows, cols, ?_⟩
      exact (RingHom.map_det (Ideal.Quotient.mk I) _).symm
