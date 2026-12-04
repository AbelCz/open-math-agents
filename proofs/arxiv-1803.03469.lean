import OMAStatements.S_arxiv_1803_03469

-- Problem: Deconvolution with Unknown Error Distribution Interpreted as Blind Isotonic Regression
-- Upstream: formal-conjectures statements/arxiv-1803.03469.lean:0 (declaration OMA.S_arxiv_1803_03469.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03469.main := by
  intro N q hmono hb
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  set S := (Finset.Icc 1 (N - 1)).filter (fun k => 1 / Real.sqrt N < |q (k + 1) - q k|) with hS
  have hnn : ∀ k ∈ Finset.Icc 1 (N - 1), 0 ≤ q (k + 1) - q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := hmono k (k + 1) hk.1 (by omega) (by omega)
    linarith
  have h1 : (S.card : ℝ) * (1 / Real.sqrt N) ≤ ∑ k ∈ S, (q (k + 1) - q k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    rw [hS, Finset.mem_filter] at hk
    have h0 := hnn k hk.1
    rw [abs_of_nonneg h0] at hk
    exact hk.2.le
  have h2 : ∑ k ∈ S, (q (k + 1) - q k) ≤ ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ => hnn k hk)
  have h3 : ∑ k ∈ Finset.Icc 1 (N - 1), (q (k + 1) - q k) = q N - q 1 := by
    have e : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e, Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub (fun i => q (1 + i)) (N - 1)
    rw [show 1 + (N - 1) = N by omega, add_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 1 + i + 1 = 1 + (i + 1) by ring]
  have h4 : q N - q 1 ≤ 1 := by
    have a1 := hb N hN le_rfl
    have a2 := hb 1 le_rfl hN
    linarith
  have key : (S.card : ℝ) ≤ Real.sqrt N := by
    have : (S.card : ℝ) * (1 / Real.sqrt N) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one hsq] at this
    exact this
  exact Nat.le_floor key
