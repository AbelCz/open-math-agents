import OMAStatements.S_arxiv_1909_01972
import Mathlib

open MeasureTheory

open OMA.S_arxiv_1909_01972 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφi hφ
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hconst : ∑ _y : V, (Fintype.card V : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, hn]
  have h1 : ∀ x, ∑ y, green P x y = 0 := by
    intro x
    unfold green
    rw [← integral_finset_sum _ (fun y _ => hint x y)]
    have : ∀ t, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hrow, hconst, sub_self]
    simp [this]
  have h2 : ∀ y, ∑ x, green P x y = 0 := by
    intro y
    unfold green
    rw [← integral_finset_sum _ (fun x _ => hint x y)]
    have : ∀ t, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hcol, hconst, sub_self]
    simp [this]
  refine ⟨h1, h2, ?_⟩
  have hsq : ∀ ω, (∑ x, φ x ω) ^ 2 = ∑ x, ∑ y, φ x ω * φ y ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  have hI : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    simp_rw [hsq]
    exact integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hφi x y
  have hz : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    simp_rw [hsq]
    rw [integral_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hφi x y]
    have : ∀ x, ∫ ω, ∑ y, φ x ω * φ y ω ∂μ = 0 := by
      intro x
      rw [integral_finset_sum _ fun y _ => hφi x y]
      simp_rw [hφ]
      exact h1 x
    simp [this]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI).mp hz
  filter_upwards [hae] with ω hω
  have : (∑ x, φ x ω) = 0 := by simpa using hω
  rw [this, zero_div]
