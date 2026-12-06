import OMAStatements.S_arxiv_1801_07200

-- Problem: Blob algebra approach to modular representation theory
-- Upstream: formal-conjectures statements/arxiv-1801.07200.lean:0 (declaration OMA.S_arxiv_1801_07200.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200.main := by
  intro n l e _ _ _ charge _ tableau k _ i j _
  unfold OMA.S_arxiv_1801_07200.addableResidue OMA.S_arxiv_1801_07200.onWall
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  set hi := OMA.S_arxiv_1801_07200.height tableau k i
  set hj := OMA.S_arxiv_1801_07200.height tableau k j
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by linarith⟩
