import OMAStatements.S_mo_358157
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hc hi
  have hme : MeasurableEmbedding i := by
    refine ⟨hi, hc.measurable, ?_⟩
    · intro s hs
      have key : i '' s = ⋃ n, i '' (s ∩ compactCovering X n) := by
        rw [← Set.image_iUnion, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
      rw [key]
      refine MeasurableSet.iUnion fun n => ?_
      haveI : CompactSpace (compactCovering X n) := isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
      have hce : Topology.IsClosedEmbedding (fun x : compactCovering X n => i x.1) :=
        Continuous.isClosedEmbedding (hc.comp continuous_subtype_val) (hi.comp Subtype.val_injective)
      have h1 := hce.measurableEmbedding.measurableSet_image'
        (measurable_subtype_coe hs : MeasurableSet (Subtype.val ⁻¹' s : Set (compactCovering X n)))
      have h2 : (fun x : compactCovering X n => i x.1) '' (Subtype.val ⁻¹' s) = i '' (s ∩ compactCovering X n) := by
        rw [show (fun x : compactCovering X n => i x.1) = i ∘ Subtype.val from rfl, Set.image_comp,
          Subtype.image_preimage_coe, Set.inter_comm]
      rwa [h2] at h1
  refine ⟨hme, hme.equivRange, fun x => ?_⟩
  simp
