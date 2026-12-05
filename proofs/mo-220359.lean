import OMAStatements.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl; simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im]
    have : v.im * u.re / Complex.normSq u - v.re * u.im / Complex.normSq u
        = (u.re * v.im - u.im * v.re) / Complex.normSq u := by ring
    rw [this]; exact div_pos h hn
  · refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    have : u.re * (u * τ).im - u.im * (u * τ).re = Complex.normSq u * τ.im := by
      simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]; ring
    rw [this]; exact mul_pos hn hτ
