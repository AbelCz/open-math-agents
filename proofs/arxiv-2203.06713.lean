import OMAStatements.S_arxiv_2203_06713
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2203_06713 in
open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T hstoch rank hrank hcover hcompat hlaw
  have hstep : ∀ n, ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n + 1) ω := by
    intro n
    rw [ae_iff]
    let ι := {p : (Fin (n + 1) → S) × S // ¬ p.1 (Fin.last n) ⋖ p.2}
    let U : ι → Set Ω := fun p => history Y p.1.1 ∩ {ω | Y (n + 1) ω = p.1.2}
    have hU : ∀ p : ι, μ (U p) = 0 := by
      intro p
      have h0 : T (p.1.1 (Fin.last n)) p.1.2 = 0 := by
        by_contra h
        exact p.2 ((hcompat _ _).1 h)
      simp only [U]
      rw [hlaw n p.1.1 p.1.2, h0, mul_zero]
    have hnull : μ (⋃ p, U p) = 0 := measure_iUnion_null hU
    refine measure_mono_null ?_ hnull
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    refine Set.mem_iUnion.2 ⟨⟨(fun i => Y i ω, Y (n + 1) ω), ?_⟩, ?_, ?_⟩
    · simpa using hω
    · intro i; rfl
    · rfl
  have hrk : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n := by
    have := ae_all_iff.2 hstep
    filter_upwards [this] with ω hω n
    induction n with
    | zero => simp
    | succ k ih => rw [← hcover _ _ (hω k), ih]; ring
  refine ⟨hrk, ?_⟩
  intro x hx n
  have hmeas : MeasurableSet {y : S | rank y = rank x + n} := (Set.to_countable _).measurableSet
  refine ⟨Measure.map (Y n) μ, Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply (hY n) hmeas]
    have hae : ∀ᵐ ω ∂μ, Y n ω ∈ {y : S | rank y = rank x + n} := by
      filter_upwards [hrk, hx] with ω h1 h2
      show rank (Y n ω) = rank x + n
      rw [h1 n, h2]
    have h0 : μ ((Y n) ⁻¹' {y : S | rank y = rank x + n})ᶜ = 0 := ae_iff.1 hae
    exact (prob_compl_eq_zero_iff ((hY n) hmeas)).1 h0
  · intro y hy
    rw [Measure.map_apply (hY n) (measurableSet_singleton y)]
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hrk, hx] with ω h1 h2
    constructor
    · intro h
      exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have h3 : rank y = rank x + k := by rw [← hk, h1 k, h2]
      have : k = n := by omega
      subst this
      exact hk
