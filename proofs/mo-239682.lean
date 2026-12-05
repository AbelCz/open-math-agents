import OMAStatements.S_mo_239682

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr h1 hn
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hpos : 0 < ‖r - 1‖ := norm_pos_iff.mpr hne
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    rw [← geom_sum_eq h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => pow_add r s j
  have hb : ‖∑ j ∈ Finset.range n, r ^ (s + j)‖ ≤ 2 / ‖r - 1‖ := by
    rw [e, norm_mul, norm_pow, hr, one_pow, one_mul, norm_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hr]; norm_num
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hnR]
  calc _ ≤ 2 / ‖r - 1‖ := hb
    _ = _ := by field_simp
