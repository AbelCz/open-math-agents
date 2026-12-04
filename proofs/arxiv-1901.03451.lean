import OMAStatements.S_arxiv_1901_03451

-- Problem: Intrinsic linking and knotting in tournaments
-- Upstream: formal-conjectures statements/arxiv-1901.03451.lean:0 (declaration OMA.S_arxiv_1901_03451.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge hd hp hin h1 h2
  have i2 := hin 2
  have i3 := hin 3
  have i6 := hin 6
  rw [Fin.sum_univ_seven] at i2 i3 i6
  have p23 := hp 2 3 (by decide)
  have p26 := hp 2 6 (by decide)
  have p36 := hp 3 6 (by decide)
  have d2 := hd 2
  have d3 := hd 3
  have d6 := hd 6
  have e2 := h2 2 (by decide)
  have e3 := h2 3 (by decide)
  have e6 := h2 6 (by decide)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show ¬ ((1 : Fin 7) = 4 ∨ (1 : Fin 7) = 5) by decide, show ¬ ((4 : Fin 7) = 5) by decide,
    show ¬ ((2 : Fin 7) = 3 ∨ (2 : Fin 7) = 6) by decide, show ¬ ((3 : Fin 7) = 6) by decide,
    not_false_eq_true]
  omega
