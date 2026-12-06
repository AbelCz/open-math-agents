import OMAStatements.S_mo_224714

open OMA.S_mo_224714

theorem OMA.solution : type_of% @OMA.S_mo_224714.main := by
  intro A B a
  have hmem : ∀ v : A ⊕ B, v ∈ treePart (A := A) (B := B) a ↔ v = Sum.inl a ∨ v.isRight := fun v => Iff.rfl
  have hroot : ∀ v : ↥(treePart (A := A) (B := B) a), v.1 = Sum.inl a ∨ ∃ b, v.1 = Sum.inr b := by
    rintro ⟨v, hv⟩
    rcases (hmem v).1 hv with h | h
    · exact Or.inl h
    · cases v with
      | inl _ => simp at h
      | inr b => exact Or.inr ⟨b, rfl⟩
  have hadjr : ∀ b : B, (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b) := by
    intro b; simp
  have hconn : ((completeBipartiteGraph A B).induce (treePart a)).Connected := by
    have hr : ∀ v : ↥(treePart (A := A) (B := B) a),
        ((completeBipartiteGraph A B).induce (treePart a)).Reachable v ⟨Sum.inl a, (hmem _).2 (Or.inl rfl)⟩ := by
      intro v
      rcases hroot v with h | ⟨b, h⟩
      · have : v = ⟨Sum.inl a, (hmem _).2 (Or.inl rfl)⟩ := Subtype.ext h
        rw [this]
      · apply SimpleGraph.Adj.reachable
        show (completeBipartiteGraph A B).Adj v.1 (Sum.inl a)
        rw [h]; exact (hadjr b).symm
    haveI : Nonempty ↥(treePart (A := A) (B := B) a) := ⟨⟨Sum.inl a, (hmem _).2 (Or.inl rfl)⟩⟩
    exact ⟨fun u v => (hr u).trans (hr v).symm⟩
  refine ⟨⟨hconn, ?_⟩, ?_⟩
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro x y hxy
    rw [SimpleGraph.isBridge_iff]
    intro hr
    have hxy' : (completeBipartiteGraph A B).Adj x.1 y.1 := hxy
    -- one of x, y is a right vertex; it becomes isolated after the edge is removed
    have iso : ∀ (u w : ↥(treePart (A := A) (B := B) a)) (b : B), u.1 = Sum.inr b →
        (completeBipartiteGraph A B).Adj u.1 w.1 →
        (((completeBipartiteGraph A B).induce (treePart a)).deleteEdges {s(u, w)}).Reachable u w → False := by
      intro u w b hu huw hr
      have key : ∀ p q : ↥(treePart (A := A) (B := B) a),
          (((completeBipartiteGraph A B).induce (treePart a)).deleteEdges {s(u, w)}).Reachable p q →
          p = u → q = u := by
        intro p q hpq
        obtain ⟨wk⟩ := hpq
        induction wk with
        | nil => exact fun h => h
        | @cons s0 v0 e0 h _ ih =>
          intro hp
          subst hp
          exfalso
          have h1 : (completeBipartiteGraph A B).Adj s0.1 v0.1 := (SimpleGraph.deleteEdges_adj.1 h).1
          have h2 : s(s0, v0) ∉ ({s(s0, w)} : Set (Sym2 _)) := (SimpleGraph.deleteEdges_adj.1 h).2
          have hr' : v0 = w := by
            rcases hroot v0 with h3 | ⟨b', h3⟩
            · rcases hroot w with h4 | ⟨b'', h4⟩
              · exact Subtype.ext (h3.trans h4.symm)
              · rw [h4] at huw; simp [hu] at huw
            · rw [hu, h3] at h1; simp at h1
          subst hr'
          exact h2 (by simp)
      exact absurd (key u w hr rfl) (by
        rintro rfl
        exact (completeBipartiteGraph A B).loopless.irrefl _ huw)
    rcases hroot x with hx | ⟨b, hx⟩
    · rcases hroot y with hy | ⟨b, hy⟩
      · rw [hx, hy] at hxy'; simp at hxy'
      · apply iso y x b hy hxy'.symm
        rw [Sym2.eq_swap]
        exact hr.symm
    · exact iso x y b hx hxy' hr
  · intro x hx y hy hxy
    rcases x with a' | b'
    · rcases y with a'' | b''
      · simp at hxy
      · apply hy; exact (hmem _).2 (Or.inr rfl)
    · apply hx; exact (hmem _).2 (Or.inr rfl)
