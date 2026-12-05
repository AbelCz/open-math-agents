import OMAStatements.S_mo_271281
import Mathlib

open Set TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro h
    exact NoetherianSpace.isCompact univ
  · intro hc
    rw [noetherianSpace_iff_isCompact]
    have hcov : ∀ x : A, ∃ e : OpenPartialHomeomorph A B, x ∈ e.source := fun x => by
      obtain ⟨e, hx, _⟩ := hf x
      exact ⟨e, hx⟩
    choose e he using hcov
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => (e x).source)
      (fun x => (e x).open_source) (fun x _ => Set.mem_iUnion.mpr ⟨x, he x⟩)
    intro s
    have hs : s = ⋃ x ∈ t, s ∩ (e x).source := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · intro hy
        have := ht (mem_univ y)
        simp only [mem_iUnion] at this
        obtain ⟨x, hx, hyx⟩ := this
        exact ⟨x, hx, hy, hyx⟩
      · rintro ⟨x, _, hy, _⟩
        exact hy
    rw [hs]
    refine (t.finite_toSet.isCompact_biUnion fun x _ => ?_)
    haveI : NoetherianSpace (e x).source := by
      have h1 : NoetherianSpace (e x).target := inferInstance
      exact (noetherianSpace_iff_of_homeomorph (e x).toHomeomorphSourceTarget).mpr h1
    have h2 := (NoetherianSpace.isCompact (Subtype.val ⁻¹' s : Set (e x).source)).image
      continuous_subtype_val
    convert h2 using 1
    ext y
    simp only [mem_inter_iff, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
