import OMAStatements.S_mo_341608

-- Problem: Generalization of Menger's theorem to infinite graphs
-- Upstream: formal-conjectures statements/mo-341608.lean:0 (declaration OMA.S_mo_341608.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_341608

theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hch hall
  classical
  obtain ⟨f, hinj, hf⟩ :=
    (@Finset.all_card_le_biUnion_card_iff_exists_injective _ _ (Classical.decEq _) choices).1 hall
  let mid : A → Option V := fun a => match f a with
    | .inl m => some m
    | .inr _ => none
  have hmid : ∀ a : A, validRoute edge A B a (sink a) (mid a) := by
    intro a
    have h := hch a (f a) (hf a)
    simp only [mid]
    cases hfa : f a with
    | inl m => rw [hfa] at h; exact h
    | inr a' => rw [hfa] at h; exact h.2
  have hmA : ∀ a m, mid a = some m → m ∉ A ∧ m ∉ B := by
    intro a m hm
    have := hmid a
    rw [hm] at this
    exact ⟨this.1, this.2.1⟩
  have hmid_inj : ∀ a b m, mid a = some m → mid b = some m → a = b := by
    intro a b m ha hb
    apply hinj
    simp only [mid] at ha hb
    cases hfa : f a <;> cases hfb : f b <;> simp_all
  refine ⟨mid, hmid, ?_⟩
  intro a b hab
  rw [Set.disjoint_left]
  have hsink : (sink a : V) ≠ sink b := fun h => hab (sink.injective (Subtype.ext h))
  have hab' : (a : V) ≠ b := fun h => hab (Subtype.ext h)
  have hAB' : ∀ x y : A, (x : V) ≠ (sink y : V) := fun x y h =>
    Set.disjoint_left.1 hAB x.2 (h ▸ (sink y).2)
  intro v hv hv'
  simp only [routeVertices, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_setOf_eq] at hv hv'
  rcases hv with (h1 | h1) | h1 <;> rcases hv' with (h2 | h2) | h2
  · exact hab' (h1.symm.trans h2)
  · exact hAB' a b (h1.symm.trans h2)
  · exact (hmA b v h2).1 (h1 ▸ a.2)
  · exact hAB' b a (h2.symm.trans h1)
  · exact hsink (h1.symm.trans h2)
  · exact (hmA b v h2).2 (h1 ▸ (sink a).2)
  · exact (hmA a v h1).1 (h2 ▸ b.2)
  · exact (hmA a v h1).2 (h2 ▸ (sink b).2)
  · exact hab (hmid_inj a b v h1 h2)
