import OMAStatements.S_mo_180654

open OMA.S_mo_180654 in
theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _ τ
  letI : TopologicalSpace (TopologicalSpace.Closeds X) := τ
  have hind : Topology.IsInducing (membership (X := X)) := ⟨rfl⟩
  have hinj : Function.Injective (membership (X := X)) := by
    intro s t h
    ext x
    have := congrFun h x
    simp only [membership, decide_eq_decide] at this
    exact this
  have hmc : Continuous (membership (X := X)) := hind.continuous
  have hev : ∀ x : X, Continuous (fun s : TopologicalSpace.Closeds X => membership s x) :=
    fun x => (continuous_apply x).comp hmc
  refine ⟨(Topology.IsEmbedding.mk hind hinj).t2Space, ?_, ?_, ?_⟩
  · rw [hind.continuous_iff]
    refine continuous_pi (fun x => ?_)
    have h1 : Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (membership st.1 x, membership st.2 x)) :=
      ((hev x).comp continuous_fst).prodMk ((hev x).comp continuous_snd)
    have h2 : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
    convert h2.comp h1 using 1
    ext st
    simp only [membership, Function.comp]
    by_cases h1 : x ∈ (st.1 : Set X) <;> by_cases h2 : x ∈ (st.2 : Set X) <;> simp [h1, h2]
  · rw [hind.continuous_iff]
    refine continuous_pi (fun x => ?_)
    have h1 : Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (membership st.1 x, membership st.2 x)) :=
      ((hev x).comp continuous_fst).prodMk ((hev x).comp continuous_snd)
    have h2 : Continuous (fun p : Bool × Bool => p.1 || p.2) := continuous_of_discreteTopology
    convert h2.comp h1 using 1
    ext st
    simp only [membership, Function.comp]
    by_cases h1 : x ∈ (st.1 : Set X) <;> by_cases h2 : x ∈ (st.2 : Set X) <;> simp [h1, h2]
  · intro hT1
    constructor
    · intro h
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have := h ⟨{x}, isClosed_singleton⟩
      simpa using this
    · intro hD s
      exact isClosed_discrete _
