import OMAStatements.S_mo_254454

-- Problem: Sequence of formulae and limit objects
-- Upstream: formal-conjectures statements/mo-254454.lean:0 (declaration OMA.S_mo_254454.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology OMA.S_mo_254454 in
theorem OMA.solution : type_of% @OMA.S_mo_254454.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ x x₀ P hx hc hev i
    exact (hc i).mem_of_tendsto hx (Filter.eventually_atTop.2 ⟨i, fun j hj => hev i j hj⟩)
  · intro V G v
    unfold AtMostOneNeighbor
    have hb : ∀ y, G.Adj v y → y ∈ G.ball v 2 := by
      intro y hy
      rw [SimpleGraph.mem_ball]
      have h1 : G.edist y v ≤ 1 := by
        simpa using G.edist_le hy.symm.toWalk
      exact lt_of_le_of_lt h1 (by norm_num)
    constructor
    · intro h y z hy hz
      exact Subtype.ext (h y.1 z.1 hy hz)
    · intro h y z hy hz
      have := h ⟨y, hb y hy⟩ ⟨z, hb z hz⟩ hy hz
      exact congrArg Subtype.val this
  · refine ⟨SimpleGraph.pathGraph 3, 0, 1, SimpleGraph.pathGraph_connected 2, one_pos, ?_, 1, ?_⟩
    · intro v hv
      rw [SimpleGraph.mem_ball] at hv
      have : v = 0 := by
        have h0 : (SimpleGraph.pathGraph 3).edist v 0 = 0 := by
          simpa using hv
        exact (SimpleGraph.edist_eq_zero_iff).1 h0
      subst this
      intro y z hy hz
      simp only [SimpleGraph.pathGraph_adj] at hy hz
      ext
      omega
    · intro h
      have := h 0 2 (by simp [SimpleGraph.pathGraph_adj]) (by simp [SimpleGraph.pathGraph_adj])
      exact absurd this (by decide)
