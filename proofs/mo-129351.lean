import OMAStatements.S_mo_129351

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  have hu : Orthonormal ℂ (fun i : Fin (n + 1) => v i.val) := hv.comp _ Fin.val_injective
  have h0 : ‖v 0‖ = 1 := hv.1 0
  refine ⟨fun i => (innerSL ℂ (v 0)).smulRight (v i.val),
    fun i => (innerSL ℂ (v i.val)).smulRight (v 0), ?_, ?_⟩
  · intro X Y hX hY
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    have key : ∀ w, (∑ i : Fin (n + 1), ((innerSL ℂ (v 0)).smulRight (v i.val)) * X *
        ((innerSL ℂ (v i.val)).smulRight (v 0)) * Y) w =
        (inner ℂ (v 0) (X (v 0))) • ∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val := by
      intro w
      simp [ContinuousLinearMap.sum_apply, Finset.smul_sum, smul_smul, mul_comm]
    rw [key, norm_smul]
    have h1 : ‖inner ℂ (v 0) (X (v 0))‖ ≤ 1 := by
      calc ‖inner ℂ (v 0) (X (v 0))‖ ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
        _ ≤ 1 := by
          have := X.le_opNorm (v 0)
          rw [h0] at this ⊢
          nlinarith [norm_nonneg (X (v 0))]
    have h2 : ‖∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val‖ ≤ ‖w‖ := by
      have hsq : ‖∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val‖ ^ 2 =
          ∑ i : Fin (n + 1), ‖inner ℂ (v i.val) (Y w)‖ ^ 2 := by
        have := hu.inner_sum (fun i => inner ℂ (v i.val) (Y w)) (fun i => inner ℂ (v i.val) (Y w))
          Finset.univ
        have h3 : (inner ℂ (∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val)
            (∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val) : ℂ) =
            ((‖∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val‖ : ℝ) : ℂ) ^ 2 :=
          inner_self_eq_norm_sq_to_K _
        rw [h3] at this
        have h4 : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
          intro z; rw [Complex.conj_mul']
        simp only [h4] at this
        exact_mod_cast this
      have hb := hu.sum_inner_products_le (𝕜 := ℂ) (Y w) (s := Finset.univ)
      have hY' : ‖Y w‖ ≤ ‖w‖ := (Y.le_opNorm w).trans (by nlinarith [norm_nonneg w])
      have : ‖∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [hsq]; nlinarith [norm_nonneg (Y w), norm_nonneg w]
      exact le_of_sq_le_sq (by simpa using this) (norm_nonneg w) |> fun h => by
        nlinarith [norm_nonneg (∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val), norm_nonneg w]
    calc ‖inner ℂ (v 0) (X (v 0))‖ * ‖∑ i : Fin (n + 1), (inner ℂ (v i.val) (Y w)) • v i.val‖
        ≤ 1 * ‖w‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 * ‖w‖ := rfl
  · have hv0 : (∑ i : Fin (n + 1), ((innerSL ℂ (v i.val)).smulRight (v 0)) *
        ((innerSL ℂ (v 0)).smulRight (v i.val))) (v 0) = ((n + 1 : ℕ) : ℂ) • v 0 := by
      have hn : ∀ k, ‖v k‖ = 1 := hv.1
      simp [hn]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      push_cast
      rfl
    have := ContinuousLinearMap.le_opNorm (∑ i : Fin (n + 1), ((innerSL ℂ (v i.val)).smulRight (v 0)) *
        ((innerSL ℂ (v 0)).smulRight (v i.val))) (v 0)
    rw [hv0, norm_smul, h0, mul_one, Complex.norm_natCast] at this
    push_cast at this
    linarith
