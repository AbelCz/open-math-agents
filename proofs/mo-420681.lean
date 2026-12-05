import OMAStatements.S_mo_420681

open Set MeasureTheory

lemma ms_sigma {ι : Type} {β : ι → Type} [∀ i, MeasurableSpace (β i)] (T : Set (Σ i, β i)) :
    MeasurableSet T ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' T) := by
  rw [Sigma.instMeasurableSpace]
  simp only [MeasurableSpace.measurableSet_iInf]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hdisj hcover
  have hex : ∀ y : ℝ, ∃ i, y ∈ s i := fun y => by
    have : y ∈ ⋃ i, s i := by rw [hcover]; trivial
    simpa using this
  choose idx hidx using hex
  have huniq : ∀ y i, y ∈ s i → idx y = i := by
    intro y i hy
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hidx y) hy
  let E : (Σ i, s i) ≃ ℝ :=
    { toFun := fun p => p.2.1
      invFun := fun y => ⟨idx y, ⟨y, hidx y⟩⟩
      left_inv := by
        rintro ⟨i, x, hx⟩
        have hi : idx x = i := huniq x i hx
        subst hi
        rfl
      right_inv := fun y => rfl }
  have hmeas : Measurable E := by
    intro T hT
    rw [ms_sigma]
    intro i
    exact measurable_subtype_coe hT
  have hmeas' : Measurable E.symm := by
    intro T hT
    have : E.symm ⁻¹' T = ⋃ i, Subtype.val '' ((@Sigma.mk ℕ (fun j => s j) i) ⁻¹' T) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hy
        refine ⟨idx y, ⟨y, hidx y⟩, hy, rfl⟩
      · rintro ⟨i, ⟨z, hz⟩, hzT, rfl⟩
        have hi : idx z = i := huniq z i hz
        subst hi
        exact hzT
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (hs i).subtype_image ((ms_sigma _).mp hT i)
  refine ⟨⟨E, hmeas, hmeas'⟩, ?_⟩
  exact continuous_sigma fun i => continuous_subtype_val
