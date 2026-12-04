import OMAStatements.S_arxiv_2602_17823
import Mathlib

open OMA.S_arxiv_2602_17823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823.main := by
  intro n K c h D _ _ _ _ hDc hD hbound x κ r hκ hr
  have hderiv : ∀ q : ℝ, HasDerivAt (fun q : ℝ => h (x + q • κ)) (D (x + q • κ) κ) q := by
    intro q
    have hin : HasDerivAt (fun q : ℝ => x + q • κ) κ q := by
      have := ((hasDerivAt_id q).smul_const κ).const_add x
      simpa using this
    exact (hD (x + q • κ)).comp_hasDerivAt q hin
  have hcont : Continuous fun q : ℝ => D (x + q • κ) κ := by
    have : Continuous fun q : ℝ => D (x + q • κ) :=
      hDc.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact this.clm_apply continuous_const
  have hftc : ∫ q in (0 : ℝ)..r, D (x + q • κ) κ = h (x + r • κ) - h (x + (0 : ℝ) • κ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hderiv q)
      (hcont.intervalIntegrable _ _)
  have hint : ∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ) = h (x + r • κ) - h x - r * c κ := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), hftc, intervalIntegral.integral_const]
    simp
  refine ⟨hint.symm, ?_⟩
  have hnn : 0 ≤ ∫ q in (0 : ℝ)..r, (c κ - D (x + q • κ) κ) :=
    intervalIntegral.integral_nonneg hr (fun q _ => sub_nonneg.2 (hbound _ κ hκ))
  have hneg : ∫ q in (0 : ℝ)..r, (c κ - D (x + q • κ) κ) =
      -∫ q in (0 : ℝ)..r, (D (x + q • κ) κ - c κ) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext q
    ring
  linarith
