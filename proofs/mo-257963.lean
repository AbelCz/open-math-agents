import OMAStatements.S_mo_257963

open MeasureTheory Matrix

theorem OMA.solution : type_of% @OMA.S_mo_257963.main := by
  intro d N m μ _ Y hpos hort hrot x r
  set M : ℝ := μ.real Set.univ with hM
  set c : ℝ := ∑ i, (Y i x) ^ 2 with hc
  have hconst : ∀ y, ∑ i, (Y i y) ^ 2 = c := by
    intro y
    obtain ⟨U, hU, hUy⟩ := hrot x y
    have h1 : (∑ i, (Y i y) ^ 2) = (U *ᵥ (fun i => Y i x)) ⬝ᵥ (U *ᵥ (fun i => Y i x)) := by
      rw [hUy]; simp [dotProduct, sq]
    rw [h1, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    simp [hc, dotProduct, sq]
  have hint : c * M = N := by
    have h2 : ∫ y, ∑ i, (Y i y * Y i y) ∂μ = N := by
      rw [integral_finsetSum]
      · simp [fun i => (hort i i).2]
      · intro i _; exact (hort i i).1
    have h3 : (fun y => ∑ i, (Y i y * Y i y)) = fun _ => c := by
      funext y; rw [← hconst y]; simp [sq]
    rw [h3] at h2
    simpa [integral_const, mul_comm, hM, smul_eq_mul] using h2
  have hMne : M ≠ 0 := hpos.ne'
  have hcM : c = N / M := by field_simp; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ∀ i, (r ^ m * Y i x) ^ 2 = r ^ (2*m) * (Y i x)^2 := by intro i; ring
    simp_rw [this]; rw [← Finset.mul_sum, ← hc, hcM]; ring
  · have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hpos.le
    have : ∀ i, (r ^ m * Real.sqrt M * Y i x) ^ 2 = r ^ (2*m) * M * (Y i x)^2 := by
      intro i; have : (r ^ m * Real.sqrt M * Y i x) ^ 2 = r ^ (2*m) * (Real.sqrt M)^2 * (Y i x)^2 := by ring
      rw [this, hs]
    simp_rw [this]; rw [← Finset.mul_sum, ← hc, hcM]; field_simp
  · have : ∀ i, (r ^ m * M * Y i x) ^ 2 = r ^ (2*m) * M^2 * (Y i x)^2 := by intro i; ring
    simp_rw [this]; rw [← Finset.mul_sum, ← hc, hcM]; field_simp
  · rw [hcM]
    constructor
    · intro h
      by_cases hN : (N : ℝ) = 0
      · left; exact_mod_cast hN
      · right
        have : M ^ 2 = 1 := by field_simp at h; nlinarith [h]
        nlinarith [hpos]
    · rintro (h | h)
      · simp [h]
      · simp [h]
