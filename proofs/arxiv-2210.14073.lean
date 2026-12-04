import OMAStatements.S_arxiv_2210_14073

-- Problem: Pointwise Multipliers for Besov Spaces $B^{0,b}_{p,\infty}(\mathbb{R}^n)$ with Only Logarithmic Smoothness
-- Upstream: formal-conjectures statements/arxiv-2210.14073.lean:0 (declaration OMA.S_arxiv_2210_14073.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_alg1 (A B x c : ℝ) (hA : 0 < A) (hB : 0 < B) (hx : 0 < x)
    (h : B * (1 - c / x) ≤ A) : A⁻¹ - B⁻¹ ≤ c * (1 / (A * x)) := by
  rw [← sub_nonneg]
  have e : c * (1 / (A * x)) - (A⁻¹ - B⁻¹) = (A - B * (1 - c / x)) / (A * B) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

lemma OMA.fab_alg2 (A B x c : ℝ) (hA : 0 < A) (hB : 0 < B) (hx : 0 < x)
    (h : A * (1 + c / (x + 1)) ≤ B) : c * (1 / (B * (x + 1))) ≤ A⁻¹ - B⁻¹ := by
  rw [← sub_nonneg]
  have e : A⁻¹ - B⁻¹ - c * (1 / (B * (x + 1))) = (B - A * (1 + c / (x + 1))) / (A * B) := by
    field_simp
    ring
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

lemma OMA.fab_L1 (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    x ^ (-c) - (x + 1) ^ (-c) ≤ c * (1 / x ^ (c + 1)) := by
  have hA : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hB : 0 < (x + 1) ^ c := Real.rpow_pos_of_pos (by linarith) c
  have h1 : (x / (x + 1)) ^ c = x ^ c / (x + 1) ^ c := Real.div_rpow hx.le (by linarith) c
  have h2 : 1 - c / x ≤ (x / (x + 1)) ^ c := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have h3 : Real.log (x / (x + 1)) = - Real.log ((x + 1) / x) := by
      rw [← Real.log_inv, inv_div]
    have h4 : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h5 : (x + 1) / x - 1 = 1 / x := by
      field_simp
      ring
    have h6 := Real.add_one_le_exp (Real.log (x / (x + 1)) * c)
    have h7 : -(1 / x) * c ≤ Real.log (x / (x + 1)) * c := by
      apply mul_le_mul_of_nonneg_right _ hc.le
      rw [h3]
      linarith
    have h8 : c / x = (1 / x) * c := by ring
    linarith
  rw [h1] at h2
  have h7 : (x + 1) ^ c * (1 - c / x) ≤ x ^ c := by
    have := (le_div_iff₀ hB).1 h2
    linarith
  rw [Real.rpow_neg hx.le, Real.rpow_neg (by linarith), Real.rpow_add hx, Real.rpow_one]
  exact OMA.fab_alg1 _ _ x c hA hB hx h7

lemma OMA.fab_L2 (x c : ℝ) (hx : 0 < x) (hc : 0 < c) :
    c * (1 / (x + 1) ^ (c + 1)) ≤ x ^ (-c) - (x + 1) ^ (-c) := by
  have hx1 : 0 < x + 1 := by linarith
  have hA : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hB : 0 < (x + 1) ^ c := Real.rpow_pos_of_pos (by linarith) c
  have h1 : ((x + 1) / x) ^ c = (x + 1) ^ c / x ^ c := Real.div_rpow hx1.le hx.le c
  have h2 : 1 + c / (x + 1) ≤ ((x + 1) / x) ^ c := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have h3 : Real.log ((x + 1) / x) = - Real.log (x / (x + 1)) := by
      rw [← Real.log_inv, inv_div]
    have h4 : Real.log (x / (x + 1)) ≤ x / (x + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h5 : x / (x + 1) - 1 = -(1 / (x + 1)) := by
      field_simp
      ring
    have h6 := Real.add_one_le_exp (Real.log ((x + 1) / x) * c)
    have h7 : (1 / (x + 1)) * c ≤ Real.log ((x + 1) / x) * c := by
      apply mul_le_mul_of_nonneg_right _ hc.le
      rw [h3]
      linarith
    have h8 : c / (x + 1) = (1 / (x + 1)) * c := by ring
    linarith
  rw [h1] at h2
  have h7 : x ^ c * (1 + c / (x + 1)) ≤ (x + 1) ^ c := by
    have := (le_div_iff₀ hA).1 h2
    linarith
  rw [Real.rpow_neg hx.le, Real.rpow_neg hx1.le, Real.rpow_add hx1, Real.rpow_one]
  exact OMA.fab_alg2 _ _ x c hA hB hx h7

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hc : 0 < b - 1 := by linarith
  have hb1 : b - 1 + 1 = b := by ring
  refine ⟨1 + 1 / (b - 1), by positivity, fun k => ?_⟩
  dsimp only
  have hsum : Summable (fun j : ℕ => 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)) := by
    have h0 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ b)) := Real.summable_one_div_nat_rpow.2 hb
    have h1 := (summable_nat_add_iff (k + 1)).2 h0
    refine h1.congr ?_
    intro j
    simp only [add_assoc]
  have hnn : ∀ j : ℕ, 0 ≤ 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := by
    intro j
    positivity
  have hcast : ∀ N : ℕ, (((N + 1 + k + 1 : ℕ)) : ℝ) = ((N + k + 1 : ℕ) : ℝ) + 1 := by
    intro N
    push_cast
    ring
  have hpos : ∀ N : ℕ, (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by
    intro N
    positivity
  constructor
  · have hlow : ∀ N : ℕ, (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b)
        - (1 / (b - 1)) * ((N + k + 1 : ℕ) : ℝ) ^ (-(b - 1))
        ≤ ∑ j ∈ Finset.range N, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := by
      intro N
      induction N with
      | zero =>
        have e1 : (((0 + k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have e2 : -(b - 1) = 1 - b := by ring
        rw [e1, e2]
        simp
      | succ N ih =>
        rw [Finset.sum_range_succ, hcast N]
        have h := OMA.fab_L1 ((N + k + 1 : ℕ) : ℝ) (b - 1) (hpos N) hc
        rw [hb1] at h
        have h' : (1 / (b - 1)) * (((N + k + 1 : ℕ) : ℝ) ^ (-(b - 1))
            - (((N + k + 1 : ℕ) : ℝ) + 1) ^ (-(b - 1)))
            ≤ 1 / (((N + k + 1 : ℕ) : ℝ) ^ b) := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
          linarith
        linarith
    have hle : ∀ N : ℕ, (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b)
        - (1 / (b - 1)) * ((N + k + 1 : ℕ) : ℝ) ^ (-(b - 1))
        ≤ ∑' j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := fun N =>
      (hlow N).trans (hsum.sum_le_tsum _ (fun j _ => hnn j))
    have ht : Filter.Tendsto (fun N : ℕ => (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b)
        - (1 / (b - 1)) * ((N + k + 1 : ℕ) : ℝ) ^ (-(b - 1))) Filter.atTop
        (nhds ((1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) - (1 / (b - 1)) * 0)) := by
      apply Filter.Tendsto.sub tendsto_const_nhds
      apply Filter.Tendsto.const_mul
      have h1 : Filter.Tendsto (fun N : ℕ => ((N + k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        apply tendsto_natCast_atTop_atTop.comp
        have := Filter.tendsto_add_atTop_nat (k + 1)
        refine this.congr ?_
        intro N
        simp only [add_assoc]
      exact (tendsto_rpow_neg_atTop hc).comp h1
    have := le_of_tendsto' ht hle
    simpa using this
  · apply Real.tsum_le_of_sum_range_le hnn
    intro n
    have hup : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)
        + (1 / (b - 1)) * ((N + k + 1 : ℕ) : ℝ) ^ (-(b - 1))
        ≤ 1 / (((0 + k + 1 : ℕ) : ℝ) ^ b)
          + (1 / (b - 1)) * ((0 + k + 1 : ℕ) : ℝ) ^ (-(b - 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, hcast N]
        have h := OMA.fab_L2 ((N + k + 1 : ℕ) : ℝ) (b - 1) (hpos N) hc
        rw [hb1] at h
        have h' : 1 / ((((N + k + 1 : ℕ) : ℝ) + 1) ^ b) ≤
            (1 / (b - 1)) * (((N + k + 1 : ℕ) : ℝ) ^ (-(b - 1))
            - (((N + k + 1 : ℕ) : ℝ) + 1) ^ (-(b - 1))) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
          linarith
        linarith
    have h1 : ∑ j ∈ Finset.range n, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)
        ≤ ∑ j ∈ Finset.range (n + 1), 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := by
      rw [Finset.sum_range_succ]
      linarith [hnn n]
    have h2 : (0 : ℝ) ≤ (1 / (b - 1)) * ((n + k + 1 : ℕ) : ℝ) ^ (-(b - 1)) := by
      have := Real.rpow_pos_of_pos (hpos n) (-(b - 1))
      positivity
    have e1 : (((0 + k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have e2 : -(b - 1) = 1 - b := by ring
    have h3 := hup n
    rw [e1, e2] at h3
    rw [e2] at h2
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h4 : 1 / (((k : ℝ) + 1) ^ b) ≤ ((k : ℝ) + 1) ^ (1 - b) := by
      rw [one_div, ← Real.rpow_neg (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)
    have e3 : (1 + 1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b)
        = ((k : ℝ) + 1) ^ (1 - b) + (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) := by ring
    rw [e3]
    linarith
