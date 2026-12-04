import OMAStatements.S_arxiv_2311_18050
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    intro h
    have := hγ x0 hx0
    rw [h] at this
    simp at this
  have hb : 0 < B γ γ := hpos γ hγ0
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, Finset.mem_convexHull']
  have e : -(-(B γ γ)⁻¹ • γ) +ᵥ (0 : N) = (B γ γ)⁻¹ • γ := by
    simp
  rw [e]
  constructor
  · rintro ⟨w, hw0, hw1, hw⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hb.le (hw0 x hx), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hw, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  · rintro ⟨c, hc0, hc⟩
    have hsum : ∑ x ∈ S, c x = B γ γ := by
      have h1 : B γ (∑ x ∈ S, c x • x) = B γ γ := by rw [hc]
      rw [map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
    refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.2 hb.le) (hc0 x hx),
      ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hb.ne']
    · simp only [mul_smul]
      rw [← Finset.smul_sum, hc]
