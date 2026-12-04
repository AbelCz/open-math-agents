import OMAStatements.S_arxiv_2610_33897
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2610_33897 in
open Filter MeasureTheory in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position hcont ν hν
  set opt := optimum position with hopt
  let A : ℕ → ℕ → Set Ray := fun n K =>
    {ξ | ∃ k ≥ K, occupation position k ξ < opt - ((n : ℝ≥0∞))⁻¹}
  have hnull : ∀ n, (ν 0 : Measure Ray) (⋂ K, A n K) = 0 := by
    intro n
    have h := hν ((n : ℝ≥0∞)⁻¹) (by simp)
    apply le_antisymm _ zero_le'
    apply ge_of_tendsto' h
    intro K
    calc (ν 0 : Measure Ray) (⋂ K, A n K) ≤ (ν 0 : Measure Ray) (A n K) :=
          measure_mono (Set.iInter_subset _ K)
      _ ≤ ⨆ m, (ν m : Measure Ray) {ξ | ∃ k ≥ K, occupation position k ξ < opt - ((n : ℝ≥0∞))⁻¹} :=
          le_iSup (fun m => (ν m : Measure Ray) {ξ | ∃ k ≥ K, occupation position k ξ < opt - ((n : ℝ≥0∞))⁻¹}) 0
  have hU : (ν 0 : Measure Ray) (⋃ n, ⋂ K, A n K) = 0 := measure_iUnion_null hnull
  have hne : ∃ ξ, ξ ∉ ⋃ n, ⋂ K, A n K := by
    by_contra hcon
    push Not at hcon
    have : (ν 0 : Measure Ray) Set.univ = 0 := by
      apply le_antisymm _ zero_le'
      rw [← hU]
      exact measure_mono (fun ξ _ => hcon ξ)
    simp at this
  obtain ⟨ξ, hξ⟩ := hne
  refine ⟨ξ, le_antisymm (le_iSup (fun ξ => liminf (fun k => occupation position k ξ) atTop) ξ) ?_⟩
  have hge : ∀ n : ℕ, opt - ((n : ℝ≥0∞))⁻¹ ≤ liminf (fun k => occupation position k ξ) atTop := by
    intro n
    have h1 : ξ ∉ ⋂ K, A n K := fun h => hξ (Set.mem_iUnion.2 ⟨n, h⟩)
    rw [Set.mem_iInter] at h1
    push Not at h1
    obtain ⟨K, hK⟩ := h1
    apply le_liminf_of_le
    · isBoundedDefault
    · rw [eventually_atTop]
      refine ⟨K, fun k hk => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hK ⟨k, hk, hlt⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hL
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
  have := hge n
  rw [tsub_le_iff_right] at this
  exact this.trans (by gcongr)
