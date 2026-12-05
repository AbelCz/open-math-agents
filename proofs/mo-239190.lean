import OMAStatements.S_mo_239190

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData in
theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · letI tG : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    haveI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let 𝒢 : GroupoidData (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
      { r := id, s := id, unit := id, mul := fun a _ => a, inv := id }
    have hnt : Nontrivial (Multiplicative (ZMod 2)) := inferInstance
    have hfree : FreeAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) := by
      intro g x h
      have : x * g = x * 1 := by simpa using h
      exact mul_left_cancel this
    refine ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), Multiplicative (ZMod 2), tG, tG,
      inferInstance, inferInstance, inferInstance, 𝒢, hnt, ?_, inferInstance, inferInstance,
      ?_, hfree, ?_, ?_, ?_⟩
    · refine ⟨?_, continuous_of_discreteTopology, continuous_of_discreteTopology,
        continuous_of_discreteTopology, Topology.IsEmbedding.id, ?_, (Homeomorph.refl _).isLocalHomeomorph⟩
      · refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
          fun _ => rfl, fun _ => rfl⟩
        · intro a b h; exact ⟨rfl, h⟩
        · intros; rfl
      · exact (continuous_fst.continuousOn)
    · intro a h; rfl
    · intro g
      refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; rfl
      · intro a; rfl
      · intro a; rfl
      · intro a; rfl
      · intro a b h; rfl
    · rintro ⟨a, g⟩ h
      have h' : a = MulOpposite.op g • a := h
      have : g = 1 := hfree g a h'.symm
      subst this
      rfl
    · intro F _ _ x hx
      apply subset_closure
      refine ⟨hx, ?_⟩
      rintro ⟨a, g⟩ h1 h2
      have h1' : a = x := h1
      have h2' : MulOpposite.op g • a = x := h2
      subst h1'
      have : g = 1 := hfree g a h2'
      subst this
      rfl
  · intro X A G _ _ _ _ _ 𝒢 _ _ hP hF hA
    constructor
    · intro hS g hg γ h
      have := hS (γ, g) (by simpa [semidirect] using h)
      have h2 : g = 1 := by
        have := congrArg Prod.snd this
        simpa [semidirect] using this
      exact hg h2
    · intro hc ⟨γ, g⟩ h
      have h' : 𝒢.r γ = MulOpposite.op g • 𝒢.s γ := h
      by_cases hg : g = 1
      · subst hg
        have h3 : 𝒢.r γ = 𝒢.s γ := by simpa using h'
        have := hP γ h3
        exact congrArg (fun z => (z, (1 : G))) this
      · exact absurd h' (hc g hg γ)
