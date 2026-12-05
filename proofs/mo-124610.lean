import OMAStatements.S_mo_124610

-- Problem: Extending a Hilbert space isometrically
-- Upstream: formal-conjectures statements/mo-124610.lean:0 (declaration OMA.S_mo_124610.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Topology in
theorem L1_124610 {H F X : Type} [MetricSpace H] [CompleteSpace H] [MetricSpace F]
    [TopologicalSpace X] (g : H → F) (v : F → X) (hg : Isometry g) (hv : IsInducing v)
    (hvr : IsClosed (range v)) (hvi : Function.Injective v) :
    IsEmbedding (v ∘ g) ∧ IsClosed (range (v ∘ g)) := by
  have hve : IsClosedEmbedding v := ⟨⟨hv, hvi⟩, hvr⟩
  refine ⟨hve.toIsEmbedding.comp hg.isEmbedding, ?_⟩
  rw [range_comp]
  exact hve.isClosedMap _ hg.isClosedEmbedding.isClosed_range

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf F g
  have hfg : (f : H → X) = Subtype.val ∘ g := rfl
  constructor
  · rintro ⟨d, htop, hiso⟩
    have hinj : Function.Injective (Subtype.val : F → X) := Subtype.val_injective
    have hFcl : IsClosed (closure (range (f : H → X))) := isClosed_closure
    have hr : IsClosed (range (Subtype.val : F → X)) := by
      rw [Subtype.range_coe]; exact hFcl
    have h := @L1_124610 H F X _ _ d _ g Subtype.val hiso
      (@IsInducing.mk F X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ Subtype.val htop) hr hinj
    rw [← hfg] at h
    exact h
  · rintro ⟨hemb, hcl⟩
    have hsurj : Function.Surjective g := by
      intro y
      have : (y : X) ∈ range (f : H → X) := by
        have h0 : (y : X) ∈ closure (range (f : H → X)) := y.2
        exact hcl.closure_subset h0
      obtain ⟨x, hx⟩ := this
      exact ⟨x, Subtype.ext hx⟩
    have hinjg : Function.Injective g := fun x y h => hf (congrArg Subtype.val h)
    let e : H ≃ F := Equiv.ofBijective g ⟨hinjg, hsurj⟩
    let d : MetricSpace F := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨d, ?_, ?_⟩
    · have hfe : (f : H → X) ∘ e.symm = Subtype.val := by
        funext y
        obtain ⟨x, rfl⟩ := hsurj y
        show f (e.symm (e x)) = _
        rw [e.symm_apply_apply]
      show TopologicalSpace.induced e.symm (inferInstance : TopologicalSpace H) = _
      have h1 : (inferInstance : TopologicalSpace H) = TopologicalSpace.induced (f : H → X) inferInstance :=
        hemb.eq_induced
      calc TopologicalSpace.induced e.symm (inferInstance : TopologicalSpace H)
          = TopologicalSpace.induced e.symm (TopologicalSpace.induced (f : H → X) inferInstance) :=
            congrArg _ h1
        _ = TopologicalSpace.induced ((f : H → X) ∘ e.symm) inferInstance := induced_compose
        _ = _ := by rw [hfe]
    · letI : MetricSpace F := d
      refine Isometry.of_dist_eq fun x y => ?_
      show dist (e.symm (g x)) (e.symm (g y)) = dist x y
      have : g x = e x := rfl
      have h2 : g y = e y := rfl
      rw [this, h2, e.symm_apply_apply, e.symm_apply_apply]
