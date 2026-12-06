import OMAStatements.S_arxiv_1812_10258

-- Problem: Divisibility of Lee's class and its relation with Rasmussen's invariant
-- Upstream: formal-conjectures statements/arxiv-1812.10258.lean:0 (declaration OMA.S_arxiv_1812_10258.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc f
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [f, OMA.S_arxiv_1812_10258.changeCoordinates]
  · intro x y
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, OMA.S_arxiv_1812_10258.multiply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    exact ⟨trivial, by ring⟩
  · intro x
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, OMA.S_arxiv_1812_10258.comultiply,
      OMA.S_arxiv_1812_10258.tensorChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, trivial, trivial, by ring⟩
  · intro x
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← mul_assoc]; simp
  · intro b x
    simp only [f, OMA.S_arxiv_1812_10258.changeCoordinates, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Units.val_mul, Prod.mk.injEq]
    exact ⟨trivial, by ring⟩
