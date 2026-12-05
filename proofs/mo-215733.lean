import OMAStatements.S_mo_215733

open Matrix
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_215733.main := by
  intro n A hdet r I output x
  simp only [output, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, _, hk⟩, hx⟩
    exact ⟨hx, k, hk⟩
  · rintro ⟨hx, k, hk⟩
    refine ⟨⟨k, ?_, hk⟩, hx⟩
    have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
    have hk' : (fun i => (k i : ℝ)) = A⁻¹ *ᵥ x := by
      rw [← hk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hb : |(k i : ℝ)| ≤ ∑ j, |A⁻¹ i j| := by
      have := congrFun hk' i
      rw [this, Matrix.mulVec, dotProduct]
      calc |∑ j, A⁻¹ i j * x j| ≤ ∑ j, |A⁻¹ i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A⁻¹ i j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          calc |A⁻¹ i j| * |x j| ≤ |A⁻¹ i j| * 1 := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
            _ = _ := mul_one _
    have h2 : |k i| ≤ r i := by
      have : (|k i| : ℝ) ≤ ∑ j, |A⁻¹ i j| := by simpa [Int.cast_abs] using hb
      exact Int.le_floor.mpr (by simpa using this)
    exact abs_le.mp h2
