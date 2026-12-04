import OMAStatements.S_mo_121134
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · apply Asymptotics.IsBigO.of_bound 3
    have h : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 2 ∧ x ≠ 1 := by
      apply Filter.Eventually.and
      · exact nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      · exact eventually_mem_nhdsWithin
    filter_upwards [h] with x hx
    obtain ⟨⟨h0, h2⟩, h1⟩ := hx
    have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hpos : (0 : ℝ) < 1 + x := by linarith
    have e : 1 / (1 - x ^ 2) = (x - 1)⁻¹ * (-(1 + x)⁻¹) := by
      have : 1 - x ^ 2 ≠ 0 := by
        have : 1 - x ^ 2 = -((x - 1) * (1 + x)) := by ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero hx1 hpos.ne')
      field_simp
      ring
    rw [e, norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have h3 : (1 : ℝ) / 3 ≤ (1 + x)⁻¹ := by
      rw [div_le_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ hpos]
      linarith
    have hn := norm_nonneg ((x - 1)⁻¹)
    nlinarith
  · norm_num
  · rw [Set.mem_uIcc]
    left
    constructor <;> norm_num
