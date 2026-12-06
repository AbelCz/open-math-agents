import OMAStatements.S_mo_288993

-- Problem: Enumerating pairs of disconnected cliques in a graph
-- Upstream: formal-conjectures statements/mo-288993.lean:0 (declaration OMA.S_mo_288993.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold OMA.S_mo_288993.enumerate
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
    Finset.subset_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs1, hs2⟩, t', ⟨ht0, ht1, ht2⟩, rfl, rfl⟩
    refine ⟨hs1, ht1, hs2, ht2, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvt
      have h := ht0 hvt
      rw [Finset.mem_filter] at h
      replace h := h.2
      exact (h v hv).1 rfl
    · intro v hv w hw
      have h := ht0 hw
      rw [Finset.mem_filter] at h
      replace h := h.2
      exact (h v hv).2
  · rintro ⟨hs1, ht1, hs2, ht2, hd, hn⟩
    refine ⟨s, ⟨hs1, hs2⟩, t, ⟨?_, ht1, ht2⟩, rfl, rfl⟩
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro v hv
    refine ⟨?_, hn v hv w hw⟩
    rintro rfl
    exact Finset.disjoint_left.1 hd hv hw
