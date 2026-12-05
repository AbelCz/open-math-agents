import OMAStatements.S_mo_266241

-- Problem: A variant of set cover problem reformulated
-- Upstream: formal-conjectures statements/mo-266241.lean:0 (declaration OMA.S_mo_266241.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_266241 in
theorem son44_reach {V : Type} [DecidableEq V] (skip : Bool) :
    ∀ (groups : List (Finset (Finset V))) (s t : Finset V × ℕ),
      t ∈ reachable skip groups s ↔
        ∃ cs, valid skip groups cs ∧ applyChoices s cs = t := by
  intro groups
  induction groups with
  | nil =>
    intro s t
    constructor
    · intro h
      simp only [reachable, Finset.mem_singleton] at h
      exact ⟨[], trivial, by simp [applyChoices, h]⟩
    · rintro ⟨cs, hv, hc⟩
      cases cs with
      | nil => simpa [applyChoices, reachable] using hc.symm
      | cons b bs => exact absurd hv (by simp [valid])
  | cons A rest ih =>
    intro s t
    constructor
    · intro h
      have h' : (∃ B ∈ A, t ∈ reachable skip rest (s.1 ∪ B, s.2 + 1)) ∨
          (skip = true ∧ t ∈ reachable skip rest s) := by
        cases skip
        · simp only [reachable, Bool.false_eq_true, if_false, Finset.mem_biUnion] at h
          exact Or.inl h
        · simp only [reachable, if_true, Finset.mem_union, Finset.mem_biUnion] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨rfl, h⟩
      rcases h' with ⟨B, hB, ht⟩ | ⟨hs, ht⟩
      · obtain ⟨cs, hv, hc⟩ := (ih _ _).1 ht
        exact ⟨some B :: cs, ⟨hB, hv⟩, by simpa [applyChoices] using hc⟩
      · obtain ⟨cs, hv, hc⟩ := (ih _ _).1 ht
        exact ⟨none :: cs, ⟨hs, hv⟩, by simpa [applyChoices] using hc⟩
    · rintro ⟨cs, hv, hc⟩
      cases cs with
      | nil => exact absurd hv (by simp [valid])
      | cons b bs =>
        obtain ⟨hb, hv'⟩ := hv
        cases b with
        | none =>
          have hs : skip = true := hb
          subst hs
          have : t ∈ reachable true rest s := (ih _ _).2 ⟨bs, hv', by simpa [applyChoices] using hc⟩
          simp [reachable, this]
        | some B =>
          have : t ∈ reachable skip rest (s.1 ∪ B, s.2 + 1) :=
            (ih _ _).2 ⟨bs, hv', by simpa [applyChoices] using hc⟩
          cases skip
          · simp only [reachable, Bool.false_eq_true, if_false, Finset.mem_biUnion]
            exact ⟨B, hb, this⟩
          · simp only [reachable, if_true, Finset.mem_union, Finset.mem_biUnion]
            exact Or.inl ⟨B, hb, this⟩

open OMA.S_mo_266241 in
theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _ coverCosts sizes
  constructor
  · intro n
    simp only [coverCosts, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hpU⟩, hpn⟩
      obtain ⟨cs, hv, hc⟩ := (son44_reach true groups _ _).1 hp
      refine ⟨cs, hv, ?_⟩
      rw [hc]; exact Prod.ext hpU hpn
    · rintro ⟨cs, hv, hc⟩
      refine ⟨(U, n), ⟨(son44_reach true groups _ _).2 ⟨cs, hv, hc⟩, rfl⟩, rfl⟩
  · intro n
    simp only [sizes, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hpn⟩
      obtain ⟨cs, hv, hc⟩ := (son44_reach false groups _ _).1 hp
      exact ⟨cs, hv, by rw [hc]; exact hpn⟩
    · rintro ⟨cs, hv, hc⟩
      exact ⟨applyChoices (∅, 0) cs, (son44_reach false groups _ _).2 ⟨cs, hv, rfl⟩, hc⟩
