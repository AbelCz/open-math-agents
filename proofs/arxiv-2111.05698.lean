import OMAStatements.S_arxiv_2111_05698

-- Problem: Mutually unbiased bases: polynomial optimization and symmetry
-- Upstream: formal-conjectures statements/arxiv-2111.05698.lean:0 (declaration OMA.S_arxiv_2111_05698.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    constructor
    · intro h
      rw [← hσ i, ← hσ j, h]
    · intro h
      rw [← hσ i, ← hσ j] at h
      exact σ.injective h
  · intro h
    classical
    let f : {x // x ∈ Set.range u} → {y // y ∈ Set.range v} :=
      fun x => ⟨v x.2.choose, Set.mem_range_self _⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x x' hxx
        have h1 : v x.2.choose = v x'.2.choose := congrArg Subtype.val hxx
        have h2 := (h _ _).mpr h1
        apply Subtype.ext
        rw [← x.2.choose_spec, ← x'.2.choose_spec, h2]
      · rintro ⟨y, j, rfl⟩
        refine ⟨⟨u j, Set.mem_range_self j⟩, ?_⟩
        apply Subtype.ext
        have hx : (⟨u j, Set.mem_range_self j⟩ : {x // x ∈ Set.range u}).2.choose_spec = _ := rfl
        exact (h _ _).mp (Set.mem_range_self j : u j ∈ Set.range u).choose_spec
    let e := Equiv.ofBijective f hf
    refine ⟨e.extendSubtype, fun i => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e (u i) (Set.mem_range_self i)]
    exact (h _ _).mp (Set.mem_range_self i : u i ∈ Set.range u).choose_spec
