import OMAStatements.S_mo_474055

-- Problem: Which posets arise from closed, transitive relations?
-- Upstream: formal-conjectures statements/mo-474055.lean:0 (declaration OMA.S_mo_474055.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)


namespace SON3

theorem fwd (X P : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder P]
    (R : X → X → Prop) (hRc : IsClosed {xy : X × X | R xy.1 xy.2}) (f : {x : X // R x x} → P)
    (hs : Function.Surjective f) (hiff : ∀ x y, R x.val y.val ↔ f x ≤ f y) :
    ∃ (D : Set X) (t : TopologicalSpace P), letI := t
        IsClosed D ∧ T2Space P ∧ IsClosed {uv : P × P | uv.1 ≤ uv.2} ∧
          ∃ f : D → P, Continuous f ∧ Function.Surjective f := by
  set D : Set X := {x | R x x} with hDdef
  have hD : IsClosed D := hRc.preimage (continuous_id.prodMk continuous_id)
  haveI : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  let f' : D → P := f
  letI t : TopologicalSpace P := TopologicalSpace.coinduced f' inferInstance
  have hfc : Continuous f' := continuous_coinduced_rng
  have hT : IsClosed {p : D × D | R p.1.1 p.2.1} :=
    hRc.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hS : IsClosed {p : D × D | f' p.1 = f' p.2} := by
    have : {p : D × D | f' p.1 = f' p.2} = {p : D × D | R p.1.1 p.2.1} ∩ {p : D × D | R p.2.1 p.1.1} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      rw [hiff p.1 p.2, hiff p.2 p.1]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    rw [this]
    refine hT.inter (hRc.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)))
  have hfcl : IsClosedMap f' := by
    intro C hC
    refine (isClosed_coinduced (f := f')).2 ?_
    have : f' ⁻¹' (f' '' C) = Prod.snd '' ({p : D × D | f' p.1 = f' p.2} ∩ (Prod.fst ⁻¹' C)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq, Prod.exists]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, y, ⟨hxy, hx⟩, rfl⟩
      · rintro ⟨a, b, ⟨hab, ha⟩, rfl⟩
        exact ⟨a, ha, hab⟩
    rw [this]
    exact isClosedMap_snd_of_compactSpace _ (hS.inter (hC.preimage continuous_fst))
  have hproper : IsProperMap f' := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨hfc, hfcl, fun p => ?_⟩
    obtain ⟨x, rfl⟩ := hs p
    have h1 : IsClosed (f' '' {x}) := hfcl _ isClosed_singleton
    rw [Set.image_singleton] at h1
    exact (h1.preimage hfc).isCompact
  have hpp : IsClosedMap (Prod.map f' f') := (hproper.prodMap hproper).isClosedMap
  have hsurj : Function.Surjective f' := hs
  refine ⟨D, t, hD, ?_, ?_, f', hfc, hsurj⟩
  · rw [t2_iff_isClosed_diagonal]
    have : Set.diagonal P = Prod.map f' f' '' {p : D × D | f' p.1 = f' p.2} := by
      ext ⟨a, b⟩
      simp only [Set.mem_diagonal_iff, Set.mem_image, Set.mem_setOf_eq, Prod.exists, Prod.map_apply,
        Prod.mk.injEq]
      constructor
      · rintro rfl
        obtain ⟨x, rfl⟩ := hsurj a
        exact ⟨x, x, rfl, rfl, rfl⟩
      · rintro ⟨x, y, h, rfl, rfl⟩; exact h
    rw [this]
    exact hpp _ hS
  · have : {uv : P × P | uv.1 ≤ uv.2} = Prod.map f' f' '' {p : D × D | R p.1.1 p.2.1} := by
      ext ⟨a, b⟩
      simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      constructor
      · intro h
        obtain ⟨x, rfl⟩ := hsurj a
        obtain ⟨y, rfl⟩ := hsurj b
        exact ⟨x, y, (hiff x y).2 h, rfl, rfl⟩
      · rintro ⟨x, y, h, rfl, rfl⟩; exact (hiff x y).1 h
    rw [this]
    exact hpp _ hT

theorem bwd (X P : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder P]
    (D : Set X) (t : TopologicalSpace P) (hD : IsClosed D) (hord : @IsClosed (P × P) (@instTopologicalSpaceProd P P t t) {uv : P × P | uv.1 ≤ uv.2})
    (g : D → P) (hg : @Continuous D P _ t g) (hgs : Function.Surjective g) :
    ∃ R : X → X → Prop, IsClosed {xy : X × X | R xy.1 xy.2} ∧ Transitive R ∧
        ∃ f : {x : X // R x x} → P, Function.Surjective f ∧
          ∀ x y, R x.val y.val ↔ f x ≤ f y := by
  let R : X → X → Prop := fun x y => ∃ (hx : x ∈ D) (hy : y ∈ D), g ⟨x, hx⟩ ≤ g ⟨y, hy⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · letI := t
    have hE : IsClosed {p : D × D | g p.1 ≤ g p.2} :=
      IsClosed.preimage (hg.prodMap hg) hord
    have hemb : Topology.IsClosedEmbedding (Prod.map (Subtype.val : D → X) (Subtype.val : D → X)) :=
      hD.isClosedEmbedding_subtypeVal.prodMap hD.isClosedEmbedding_subtypeVal
    have : {xy : X × X | R xy.1 xy.2} = (Prod.map (Subtype.val : D → X) (Subtype.val : D → X)) '' {p : D × D | g p.1 ≤ g p.2} := by
      ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩
      · rintro ⟨a, b, h, rfl, rfl⟩
        exact ⟨a.2, b.2, h⟩
    rw [this]
    exact hemb.isClosedMap _ hE
  · rintro x y z ⟨hx, hy, h1⟩ ⟨_, hz, h2⟩
    exact ⟨hx, hz, h1.trans h2⟩
  · refine ⟨fun x => g ⟨x.1, x.2.1⟩, ?_, ?_⟩
    · intro p
      obtain ⟨d, rfl⟩ := hgs p
      exact ⟨⟨d.1, d.2, d.2, le_rfl⟩, rfl⟩
    · intro x y
      constructor
      · rintro ⟨_, _, h⟩; exact h
      · intro h; exact ⟨x.2.1, y.2.1, h⟩

theorem main_aux :
    ∀ (X P : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder P],
      (∃ R : X → X → Prop, IsClosed {xy : X × X | R xy.1 xy.2} ∧ Transitive R ∧
        ∃ f : {x : X // R x x} → P, Function.Surjective f ∧
          ∀ x y, R x.val y.val ↔ f x ≤ f y) ↔
      (∃ (D : Set X) (t : TopologicalSpace P), letI := t
        IsClosed D ∧ T2Space P ∧ IsClosed {uv : P × P | uv.1 ≤ uv.2} ∧
          ∃ f : D → P, Continuous f ∧ Function.Surjective f) := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hRc, _, f, hs, hiff⟩
    exact fwd X P R hRc f hs hiff
  · rintro ⟨D, t, hD, _, hord, g, hg, hgs⟩
    exact bwd X P D t hD hord g hg hgs

end SON3

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := SON3.main_aux
