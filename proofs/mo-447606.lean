import OMAStatements.S_mo_447606
import Mathlib
open MeasureTheory Set

def Son18D : Type := ℝ

instance : TopologicalSpace Son18D := ⊥
instance : DiscreteTopology Son18D := ⟨rfl⟩
instance : MeasurableSpace Son18D := ⊤
instance : DiscreteMeasurableSpace Son18D := ⟨fun _ => trivial⟩
instance : BorelSpace Son18D := ⟨by
  rw [borel_eq_top_of_discrete]; rfl⟩

theorem son18_compact_finite (K : Set Son18D) (hK : IsCompact K) : K.Finite :=
  hK.finite_of_discrete

instance : (Measure.count : Measure Son18D).Regular where
  lt_top_of_isCompact K hK := by
    rw [Measure.count_apply_finite K (son18_compact_finite K hK)]
    exact ENNReal.coe_lt_top
  outerRegular A _ r hr := ⟨A, Subset.rfl, isOpen_discrete A, hr⟩
  innerRegular := by
    intro U _ r hr
    by_cases hU : U.Finite
    · exact ⟨U, Subset.rfl, hU.isCompact, hr⟩
    · have hinf : Measure.count U = ⊤ := Measure.count_apply_infinite hU
      have hr' : r ≠ ⊤ := by rw [hinf] at hr; exact hr.ne
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hr'
      obtain ⟨K, hKU, hKc⟩ := Set.Infinite.exists_subset_card_eq hU (m + 1)
      refine ⟨(K : Set Son18D), hKU, K.finite_toSet.isCompact, ?_⟩
      rw [Measure.count_apply_finite _ K.finite_toSet]
      simp [hKc]
      exact hm.trans_le le_self_add

theorem son18_open_meas (W : Set (Son18D × ℝ)) (hW : IsOpen W) : MeasurableSet W := by
  have hsec : ∀ x : Son18D, IsOpen {y : ℝ | (x, y) ∈ W} := fun x =>
    hW.preimage (continuous_const.prodMk continuous_id)
  have : W = ⋃ U ∈ TopologicalSpace.countableBasis ℝ, {x : Son18D | U ⊆ {y : ℝ | (x, y) ∈ W}} ×ˢ U := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_setOf_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨U, hU, hyU, hUW⟩ := (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open
        (show y ∈ {y : ℝ | (x, y) ∈ W} from h) (hsec x)
      exact ⟨U, hU, hUW, hyU⟩
    · rintro ⟨U, _, hUW, hyU⟩
      exact hUW hyU
  rw [this]
  refine MeasurableSet.biUnion (TopologicalSpace.countable_countableBasis ℝ) fun U hU => ?_
  exact MeasurableSet.prod (DiscreteMeasurableSpace.forall_measurableSet _)
    ((TopologicalSpace.isBasis_countableBasis ℝ).isOpen hU).measurableSet

instance : BorelSpace (Son18D × ℝ) := ⟨by
  apply le_antisymm
  · apply sup_le
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro s _
      exact MeasurableSpace.measurableSet_generateFrom
        (show IsOpen (Prod.fst ⁻¹' s : Set (Son18D × ℝ)) from (isOpen_discrete s).preimage continuous_fst)
    · show MeasurableSpace.comap Prod.snd (borel ℝ) ≤ borel (Son18D × ℝ)
      rw [MeasurableSpace.comap_le_iff_le_map]
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        (show IsOpen (Prod.snd ⁻¹' U : Set (Son18D × ℝ)) from (show IsOpen U from hU).preimage continuous_snd)
  · exact MeasurableSpace.generateFrom_le fun W hW => son18_open_meas W hW⟩

def son18e (x : Son18D) : ℝ := x

theorem son18_not :
    ¬ ((Measure.count : Measure Son18D).prod (volume : Measure ℝ)).OuterRegular := by
  intro hreg
  set Δ : Set (Son18D × ℝ) := {p | son18e p.1 = p.2} with hΔ
  have hΔc : IsClosed Δ := by
    have hf : Continuous son18e := continuous_of_discreteTopology
    exact isClosed_eq (hf.comp continuous_fst) continuous_snd
  have hΔm : MeasurableSet Δ := hΔc.measurableSet
  have h0 : ((Measure.count : Measure Son18D).prod (volume : Measure ℝ)) Δ = 0 := by
    rw [Measure.prod_apply hΔm]
    have : ∀ x : Son18D, (volume : Measure ℝ) (Prod.mk x ⁻¹' Δ) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' Δ = {son18e x} := by
        ext y; simp only [hΔ, mem_preimage, mem_setOf_eq, mem_singleton_iff]; exact eq_comm
      rw [this]; exact Real.volume_singleton
    simp [this]
  obtain ⟨U, hUΔ, hUo, hUlt⟩ := hreg.outerRegular hΔm 1 (by rw [h0]; exact one_pos)
  have hUm : MeasurableSet U := hUo.measurableSet
  rw [Measure.prod_apply hUm, lintegral_count] at hUlt
  have hpos : ∀ x : Son18D, 0 < (volume : Measure ℝ) (Prod.mk x ⁻¹' U) := by
    intro x
    refine IsOpen.measure_pos _ (hUo.preimage (continuous_const.prodMk continuous_id)) ⟨son18e x, ?_⟩
    exact hUΔ (show ((x, son18e x) : Son18D × ℝ) ∈ Δ from rfl)
  have htop : ∑' x : Son18D, (volume : Measure ℝ) (Prod.mk x ⁻¹' U) ≠ ⊤ := hUlt.ne_top
  have hc := Summable.countable_support_ennreal htop
  have hsupp : Function.support (fun x : Son18D => (volume : Measure ℝ) (Prod.mk x ⁻¹' U)) = Set.univ := by
    ext x; simpa using (hpos x).ne'
  rw [hsupp] at hc
  exact Cardinal.not_countable_real (show (Set.univ : Set ℝ).Countable from hc)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) :=
  fun h => son18_not (h Son18D ℝ Measure.count volume inferInstance inferInstance)
