import OMAStatements.S_mo_472149

-- Problem: Number of spheres in complexes constructed from a Steiner Triple System
-- Upstream: formal-conjectures statements/mo-472149.lean:0 (declaration OMA.S_mo_472149.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have uniq : ∀ v w w', (M.map π.toEmbedding).Adj v w → (M.map π.toEmbedding).Adj v w' → w = w' := by
    intro v w w' h1 h2
    rw [SimpleGraph.map_adj] at h1 h2
    obtain ⟨a, b, hab, rfl, rfl⟩ := h1
    obtain ⟨a', b', hab', ha, rfl⟩ := h2
    have : a' = a := π.injective ha
    subst this
    obtain ⟨x, _, hx⟩ := hM a'
    rw [hx b hab.symm.symm, hx b' hab'.symm.symm]
  intro u c hc
  have h1 : (M.map π.toEmbedding).Adj u c.snd := by
    have := c.adj_snd hc.not_nil
    exact this
  have h2 : (M.map π.toEmbedding).Adj u c.penultimate := by
    have := c.adj_penultimate hc.not_nil
    exact this.symm
  exact hc.snd_ne_penultimate (uniq _ _ _ h1 h2)
