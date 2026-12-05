import OMAStatements.S_mo_411905

open OMA.S_mo_411905 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨?_, ?_⟩
  · intro n A _ ⟨w, hwpos, hw⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hvμ : (A.map Complex.ofReal) *ᵥ v = μ • v := by
      have := hv.apply_eq_smul
      simpa [Matrix.toLin'_apply] using this
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hv0
      funext j
      exact absurd (h ▸ Finset.mem_univ j) (by simp)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j) hne
    set M := ‖v i‖ / w i with hM
    have hwi := hwpos i
    have hvj : ∀ j, ‖v j‖ ≤ M * w j := by
      intro j
      have := hi j (Finset.mem_univ j)
      have hwj := hwpos j
      rw [div_le_iff₀ hwj] at this
      exact this
    have hvi : 0 < ‖v i‖ := by
      by_contra hc
      have h0 : ‖v i‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
      apply hv0
      funext j
      have := hvj j
      rw [hM, h0, zero_div, zero_mul] at this
      simpa using this
    have hMpos : 0 < M := div_pos hvi hwi
    have heq := congrFun hvμ i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at heq
    have h1 : (μ - (A i i : ℂ)) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      linear_combination -heq
    have h2 : ‖μ - (A i i : ℂ)‖ * ‖v i‖ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * (M * w j) := by
      rw [← norm_mul, h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hvj j) (abs_nonneg _)
    have h3 : ∑ j ∈ Finset.univ.erase i, |A i j| * (M * w j) < A i i * ‖v i‖ := by
      have := hw i
      have e : ∑ j ∈ Finset.univ.erase i, |A i j| * (M * w j) =
          M * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have : A i i * ‖v i‖ = M * (A i i * w i) := by
        rw [hM]; field_simp
      rw [this]
      exact mul_lt_mul_of_pos_left (hw i) hMpos
    have h4 : ‖μ - (A i i : ℂ)‖ < A i i := by
      have := lt_of_le_of_lt h2 h3
      exact lt_of_mul_lt_mul_right this hvi.le
    have h5 := Complex.abs_re_le_norm (μ - (A i i : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h5
    have := (abs_le.mp h5).1
    linarith
  · refine ⟨!![1, 3/2; 3/2, 4], ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro i; fin_cases i <;> simp
    · refine ⟨0, ?_⟩
      simp [rowRadius, Fin.sum_univ_two, Finset.sum_erase_eq_sub]
      norm_num
    · refine ⟨![2, 1], by intro i; fin_cases i <;> simp, ?_⟩
      intro i
      fin_cases i <;> simp [Finset.sum_erase_eq_sub] <;> norm_num
