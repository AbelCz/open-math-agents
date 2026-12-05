import OMAStatements.S_mo_296708

open OMA.S_mo_296708 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  refine ⟨?_, ?_⟩
  · intro j
    rw [ZMod.dft_apply]
    simp only [coefficients, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold expSum
    apply Finset.sum_congr rfl
    intro n _
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (n : ZMod N)]
    simp only [Finset.mem_univ, if_true]
    rw [mul_comm]
    congr 1
    have h1 : (-(((n : ZMod N)) * -(j : ZMod N))) = ((n * j : ℕ) : ZMod N) := by push_cast; ring
    rw [h1, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    congr 1
    push_cast
    ring
  · set L := slopeBound X with hLdef
    have hL0 : 0 ≤ L := by
      apply Finset.sum_nonneg
      intro n _
      exact mul_nonneg (abs_nonneg _) (by positivity)
    have hLip : ∀ s t : ℝ, |‖expSum X t‖ - ‖expSum X s‖| ≤ L * |t - s| := by
      intro s t
      refine (abs_norm_sub_norm_le _ _).trans ?_
      unfold expSum
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [hLdef, slopeBound, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro n _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((2 * Real.pi * n * (t - s) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one, ← mul_add]
        congr 3
        push_cast; ring
      rw [h1, norm_mul]
      have h2 : ‖Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp_I_mul_ofReal]
      rw [h2, one_mul]
      have h3 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * n * (t - s))
      have h4 : ‖(2 * Real.pi * n * (t - s))‖ = 2 * Real.pi * n * |t - s| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      rw [h4] at h3
      calc |ArithmeticFunction.vonMangoldt n| * ‖Complex.exp (Complex.I * ((2 * Real.pi * n * (t - s) : ℝ) : ℂ)) - 1‖
          ≤ |ArithmeticFunction.vonMangoldt n| * (2 * Real.pi * n * |t - s|) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = _ := by ring
    set g : ℝ → ℝ := fun t => ‖expSum X t‖ with hg
    have hgc : Continuous g := by
      have : LipschitzWith (Real.toNNReal L) g := by
        refine LipschitzWith.of_dist_le_mul fun s t => ?_
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
        exact hLip t s
      exact this.continuous
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hsplit : ∫ t in (0 : ℝ)..1, g t =
        ∑ j ∈ Finset.range N, ∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g t := by
      have := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := MeasureTheory.volume)
        (a := fun k : ℕ => (k : ℝ) / N) (n := N) (fun k _ => hgc.intervalIntegrable _ _)
      simp only [Nat.cast_zero, zero_div] at this
      rw [div_self hNpos.ne'] at this
      exact this.symm
    have hpiece : ∀ j ∈ Finset.range N,
        |(∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g t) - g ((j : ℝ) / N) / N|
          ≤ L / N / N := by
      intro j _
      have hle : ((j : ℝ) / N) ≤ ((j + 1 : ℕ) : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        push_cast; linarith
      have hlen : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by
        push_cast; field_simp; ring
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) / N)
        (b := ((j + 1 : ℕ) : ℝ) / N) (f := fun t => g t - g ((j : ℝ) / N)) (C := L / N)
        (by
          intro t ht
          rw [Set.uIoc_of_le hle] at ht
          have := hLip ((j : ℝ) / N) t
          rw [Real.norm_eq_abs]
          refine this.trans ?_
          have : |t - (j : ℝ) / N| ≤ 1 / N := by
            rw [abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.2]
          calc L * |t - (j : ℝ) / N| ≤ L * (1 / N) := mul_le_mul_of_nonneg_left this hL0
            _ = L / N := by ring)
      rw [intervalIntegral.integral_sub (hgc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hlen, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)] at h1
      have e : g ((j : ℝ) / N) / N = 1 / N * g ((j : ℝ) / N) := by ring
      rw [e]
      calc _ ≤ L / N * (1 / N) := h1
        _ = L / N / N := by ring
    rw [hsplit, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hpiece).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq
    field_simp
