import OMAStatements.S_mo_460020

open Set

namespace OMA.S_mo_460020

lemma son56_totalize_some {X Y : Type*} (D : Set X) (f : D → Y) (x : X) (hx : x ∈ D) :
    totalize D f x = some (f ⟨x, hx⟩) := by
  unfold totalize; simp [hx]

lemma son56_totalize_none {X Y : Type*} (D : Set X) (f : D → Y) (x : X) (hx : x ∉ D) :
    totalize D f x = none := by
  unfold totalize; simp [hx]

theorem son56_main :
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (D : Set X) (f : D → Y),
      let _ : TopologicalSpace (Option Y) := partialTarget Y
      (Continuous (totalize D f) ↔ IsOpen D ∧ Continuous f) ∧
      (∀ K : Set X, IsCompact K → ∀ U : Set (Option Y), IsOpen U →
        (totalize D f '' K ⊆ U ↔
          U = univ ∨ ∀ x, x ∈ K → ∃ hx : x ∈ D, f ⟨x, hx⟩ ∈ Option.some ⁻¹' U)) := by
  intro X Y _ _ D f
  letI : TopologicalSpace (Option Y) := partialTarget Y
  have key : ∀ U : Set (Option Y), IsOpen U → none ∉ U →
      totalize D f ⁻¹' U = (Subtype.val : D → X) '' (f ⁻¹' (Option.some ⁻¹' U)) := by
    intro U hU hn
    ext x
    constructor
    · intro hx
      by_cases hxD : x ∈ D
      · refine ⟨⟨x, hxD⟩, ?_, rfl⟩
        have := hx
        simp only [Set.mem_preimage] at this ⊢
        rwa [son56_totalize_some D f x hxD] at this
      · exfalso
        simp only [Set.mem_preimage] at hx
        rw [son56_totalize_none D f x hxD] at hx
        exact hn hx
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
      simp only [Set.mem_preimage] at hmem ⊢
      rwa [son56_totalize_some D f y hy]
  constructor
  · constructor
    · intro hc
      have hopen_some : IsOpen (Set.range (Option.some : Y → Option Y)) := by
        refine ⟨?_, fun h => ?_⟩
        · simp
        · exfalso; simp at h
      have hD : D = totalize D f ⁻¹' (Set.range Option.some) := by
        ext x
        by_cases hx : x ∈ D
        · simp [hx, son56_totalize_some D f x hx]
        · simp [hx, son56_totalize_none D f x hx]
      refine ⟨hD ▸ hc.isOpen_preimage _ hopen_some, ?_⟩
      rw [continuous_def]
      intro V hV
      have hU : IsOpen (Option.some '' V) := by
        refine ⟨by rw [Set.preimage_image_eq _ (Option.some_injective _)]; exact hV, fun h => ?_⟩
        exfalso; simp at h
      have h1 := hc.isOpen_preimage _ hU
      have : f ⁻¹' V = (Subtype.val : D → X) ⁻¹' (totalize D f ⁻¹' (Option.some '' V)) := by
        ext ⟨x, hx⟩
        simp [son56_totalize_some D f x hx]
      rw [this]
      exact h1.preimage continuous_subtype_val
    · rintro ⟨hD, hf⟩
      rw [continuous_def]
      intro U hU
      by_cases hn : none ∈ U
      · rw [hU.2 hn]; simp
      · rw [key U hU hn]
        exact hD.isOpenMap_subtype_val _ (hf.isOpen_preimage _ hU.1)
  · intro K _ U hU
    constructor
    · intro hsub
      by_cases hn : none ∈ U
      · exact Or.inl (hU.2 hn)
      · refine Or.inr fun x hx => ?_
        have hxU : totalize D f x ∈ U := hsub ⟨x, hx, rfl⟩
        by_cases hxD : x ∈ D
        · refine ⟨hxD, ?_⟩
          simpa [son56_totalize_some D f x hxD] using hxU
        · rw [son56_totalize_none D f x hxD] at hxU
          exact absurd hxU hn
    · rintro (h | h)
      · rw [h]; exact Set.subset_univ _
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hxD, hxU⟩ := h x hx
        rw [son56_totalize_some D f x hxD]
        exact hxU

end OMA.S_mo_460020

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := OMA.S_mo_460020.son56_main
