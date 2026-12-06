import OMAStatements.S_mo_393042
import Mathlib

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal

lemma son18_back {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : (∫⁻ x, edist x x₀ ∂μ) < ∞) (S : Set X) (hS : IsSeparable S)
    (hae : ∀ᵐ x ∂μ, x ∈ S) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧ (∫⁻ p, edist p.1 p.2 ∂π) < ε := by
  intro ε hε
  have hne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hae.exists
    exact ⟨x, hx⟩
  obtain ⟨y₀, h₀⟩ := hne
  haveI : SeparableSpace S := hS.separableSpace
  let A : ℕ → SimpleFunc X X := fun n => SimpleFunc.approxOn id measurable_id S y₀ h₀ n
  have hmeas : ∀ n, Measurable fun x => edist x (A n x) := by
    intro n
    have h1 : Measurable fun p : X × (A n).range => edist p.1 (p.2 : X) :=
      measurable_from_prod_countable_left (f := fun p : X × (A n).range => edist p.1 (p.2 : X))
        fun y => by
          show Measurable fun x : X => edist x (y : X)
          exact (continuous_id.edist continuous_const).measurable
    exact h1.comp (measurable_id.prodMk ((A n).measurable.subtype_mk (h := fun x => (A n).mem_range_self x)))
  have hbd : ∫⁻ x, (edist x x₀ + edist x₀ y₀) ∂μ ≠ ∞ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨hfin.ne, edist_ne_top _ _⟩
  have hlim : Tendsto (fun n => ∫⁻ x, edist x (A n x) ∂μ) atTop (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => edist x x₀ + edist x₀ y₀)
      hmeas ?_ hbd ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      have := SimpleFunc.edist_approxOn_le (f := id) measurable_id h₀ x n
      calc edist x (A n x) = edist (A n x) x := edist_comm _ _
        _ ≤ edist y₀ x := this
        _ ≤ edist y₀ x₀ + edist x₀ x := edist_triangle _ _ _
        _ = edist x x₀ + edist x₀ y₀ := by rw [edist_comm y₀ x₀, edist_comm x₀ x, add_comm]
    · filter_upwards [hae] with x hx
      have := SimpleFunc.tendsto_approxOn (f := id) measurable_id h₀ (x := x) (subset_closure hx)
      have h2 := (tendsto_iff_edist_tendsto_0.1 this)
      simpa [edist_comm, A] using h2
  simp only [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  have hg : Measurable fun x => (x, A n x) := measurable_id.prodMk (A n).measurable
  refine ⟨(A n).range, μ.map fun x => (x, A n x), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg]
    exact Measure.map_id
  · refine (ae_map_iff hg.aemeasurable (show MeasurableSet {p : X × X | p.2 ∈ (A n).range} from (Finset.measurableSet (A n).range).preimage measurable_snd)).2 ?_
    exact Eventually.of_forall fun x => (A n).mem_range_self x
  · calc ∫⁻ p, edist p.1 p.2 ∂μ.map (fun x => (x, A n x))
        ≤ ∫⁻ x, edist x (A n x) ∂μ := lintegral_map_le _ _
      _ < ε := hn

lemma son18_fwd {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (H : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧ (∫⁻ p, edist p.1 p.2 ∂π) < ε) :
    ∃ S : Set X, IsClosed S ∧ IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S) := by
  have H' : ∀ k : ℕ, ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧ (∫⁻ p, edist p.1 p.2 ∂π) < (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k => H _ (ENNReal.pow_pos (by simp) k)
  choose F π hπ1 hπ2 hπ3 using H'
  have hgm : ∀ k, Measurable fun x => EMetric.infEdist x (F k : Set X) :=
    fun k => EMetric.continuous_infEdist.measurable
  have hint : ∀ k, ∫⁻ x, EMetric.infEdist x (F k : Set X) ∂μ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    calc ∫⁻ x, EMetric.infEdist x (F k : Set X) ∂μ
        = ∫⁻ x, EMetric.infEdist x (F k : Set X) ∂(π k).map Prod.fst := by rw [hπ1 k]
      _ = ∫⁻ p, EMetric.infEdist p.1 (F k : Set X) ∂π k := lintegral_map (hgm k) measurable_fst
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂π k := by
          refine lintegral_mono_ae ?_
          filter_upwards [hπ2 k] with p hp
          exact EMetric.infEdist_le_edist_of_mem (by exact_mod_cast hp)
      _ ≤ _ := (hπ3 k).le
  have hsum : ∑' k, ∫⁻ x, EMetric.infEdist x (F k : Set X) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hint)
    rw [ENNReal.tsum_geometric]
    simp [ENNReal.one_sub_inv_two]
  have hae : ∀ᵐ x ∂μ, ∑' k, EMetric.infEdist x (F k : Set X) < ∞ := by
    refine ae_lt_top' (Measurable.ennreal_tsum hgm).aemeasurable ?_
    rw [lintegral_tsum fun k => (hgm k).aemeasurable]
    exact hsum
  refine ⟨closure (⋃ k, (F k : Set X)), isClosed_closure, ?_, ?_⟩
  · exact (Set.countable_iUnion fun k => (F k).countable_toSet).isSeparable.closure
  · filter_upwards [hae] with x hx
    have hl : Tendsto (fun k => EMetric.infEdist x (F k : Set X)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    rw [EMetric.mem_closure_iff_infEdist_zero]
    refine le_antisymm (ge_of_tendsto' hl fun k => ?_) bot_le
    exact EMetric.infEdist_anti (Set.subset_iUnion (fun k => (F k : Set X)) k)

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := by
  intro X _ _ _ x₀ μ _ hfin
  constructor
  · exact son18_fwd μ
  · rintro ⟨S, -, hS, hae⟩
    exact son18_back x₀ μ hfin S hS hae
