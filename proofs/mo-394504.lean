import OMAStatements.S_mo_394504
open Topology

lemma restr_bij (X : Type*) [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
      [Module ℝ X] [ContinuousSMul ℝ X] (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
      Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  haveI : IsUniformAddGroup D := D.toAddSubgroup.isUniformAddGroup
  have hdr : DenseRange D.subtypeL := by
    simpa [DenseRange, Submodule.subtypeL] using hD
  have hui : IsUniformInducing D.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
  constructor
  · intro f g h
    have hfg : Set.EqOn f g (D : Set X) := fun x hx => by
      have := congrArg (fun k : D →L[ℝ] ℝ => k ⟨x, hx⟩) h
      simpa using this
    exact ContinuousLinearMap.ext (congrFun (Continuous.ext_on hD f.continuous g.continuous hfg))
  · intro g
    refine ⟨ContinuousLinearMap.extend g D.subtypeL, ?_⟩
    ext x
    exact ContinuousLinearMap.extend_eq g hdr hui x

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  refine ⟨fun D hD => restr_bij X D hD, ?_⟩
  intro D hD S value
  have hS : Dense (S : Set X) := hD.mono Submodule.subset_span
  obtain ⟨hinj, hsurj⟩ := restr_bij X S hS
  constructor
  · intro f g h
    obtain ⟨F, rfl⟩ := hsurj f
    obtain ⟨G, rfl⟩ := hsurj g
    have hFG : F = G := by
      refine ContinuousLinearMap.ext (congrFun (Continuous.ext_on hD F.continuous G.continuous ?_))
      intro x hx
      have := congrFun h ⟨x, hx⟩
      simpa [value] using this
    rw [hFG]
  · ext v
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨F, hF⟩ := hsurj f
      refine ⟨F, ?_⟩
      funext x
      have := congrArg (fun k : S →L[ℝ] ℝ => k ⟨x, Submodule.subset_span x.property⟩) hF
      simpa [value] using this
    · rintro ⟨F, rfl⟩
      exact ⟨F.comp S.subtypeL, rfl⟩
