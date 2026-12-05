import OMAStatements.S_mo_408565
import Mathlib

open OMA.S_mo_408565 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have hV : ∀ r, V r = max (min r 1) 0 := by
    intro r
    have hset : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]; tauto
    unfold V
    rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal']
    simp
  refine ⟨hV, fun hd => ?_⟩
  have h := hd.hasDerivAt
  have hr := h.tendsto_slope_zero_right
  have hl := h.tendsto_slope_zero_left
  have V0 : V 0 = 0 := by rw [hV]; simp
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (V (0 + t) - V 0) = 1 := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with t ht
    rw [V0, zero_add, hV, min_eq_left ht.2.le, max_eq_left ht.1.le]
    simp [inv_mul_cancel₀ ht.1.ne']
  have e2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (V (0 + t) - V 0) = 0 := by
    have : Set.Iio (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [this] with t ht
    rw [V0, zero_add, hV]
    have : min t 1 = t := min_eq_left (by simp at ht; linarith)
    rw [this, max_eq_right (le_of_lt ht)]
    simp
  have a1 := tendsto_nhds_unique hr (tendsto_const_nhds.congr' (e1.mono fun t ht => ht.symm))
  have a2 := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (e2.mono fun t ht => ht.symm))
  rw [a1] at a2
  exact one_ne_zero a2
