import OMAStatements.S_mo_34750

-- Problem: An elegant formulation for typed sets
-- Upstream: formal-conjectures statements/mo-34750.lean:0 (declaration OMA.S_mo_34750.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label monotone_map
  constructor
  · intro c hc hglb
    choose l hl using hglb
    refine ⟨l, fun j x => (hl x).1 ⟨j, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j x, c.π.app j (hc.lift s x) = s.π.app j x := fun j x => by
      exact types_congr_hom (hc.fac s j) x
    refine ⟨fun x => hc.lift s x, ⟨hfac, fun x => ?_⟩, ?_⟩
    · apply (hl _).2
      rintro _ ⟨j, rfl⟩
      show ls x ≤ label j (c.π.app j (hc.lift s x))
      rw [hfac j x]
      exact hls j x
    · rintro f ⟨hf1, hf2⟩
      have h := hc.uniq s (TypeCat.ofHom f) (fun j => by
        apply ConcreteCategory.hom_ext
        intro x
        exact hf1 j x)
      funext x
      have := types_congr_hom h x
      simpa using this
  · intro c hc hlub
    choose l hl using hlub
    refine ⟨l, fun j y => (hl _).1 ⟨j, y, rfl, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j y, hc.desc s (c.ι.app j y) = s.ι.app j y := fun j y => by
      exact types_congr_hom (hc.fac s j) y
    refine ⟨fun x => hc.desc s x, ⟨hfac, fun x => ?_⟩, ?_⟩
    · apply (hl _).2
      rintro _ ⟨j, y, rfl, rfl⟩
      show label j y ≤ ls (hc.desc s (c.ι.app j y))
      rw [hfac j y]
      exact hls j y
    · rintro f ⟨hf1, hf2⟩
      have h := hc.uniq s (TypeCat.ofHom f) (fun j => by
        apply ConcreteCategory.hom_ext
        intro x
        exact hf1 j x)
      funext x
      have := types_congr_hom h x
      simpa using this
