import OMAStatements.S_arxiv_2203_05234

-- Problem: Pathwise least-squares estimator for linear SPDEs with additive fractional noise
-- Upstream: formal-conjectures statements/arxiv-2203.05234.lean:0 (declaration OMA.S_arxiv_2203_05234.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_icc (u : ℕ → ℝ) : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, u k
    = ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then u k else 0) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hA
  have hg0 : (0 : ℕ → ℝ) ≤ fun k => if 1 ≤ k then a k else 0 := by
    intro k
    show (0 : ℝ) ≤ if 1 ≤ k then a k else 0
    split_ifs with h
    · exact ha k h
    · exact le_refl _
  have hgT' : Filter.Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0))
      Filter.atTop Filter.atTop := by
    refine hA.congr ?_
    intro N
    exact OMA.fab_icc a N
  have hgT : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, (if 1 ≤ k then a k else 0))
      Filter.atTop Filter.atTop := (Filter.tendsto_add_atTop_iff_nat 1).1 hgT'
  have hb0 : Filter.Tendsto (fun k => b k - L) Filter.atTop (nhds 0) := by
    simpa using hbL.sub_const L
  have hfo : (fun k : ℕ => (if 1 ≤ k then a k else 0) * (b k - L))
      =o[Filter.atTop] fun k : ℕ => (if 1 ≤ k then a k else 0) := by
    have := (Asymptotics.isBigO_refl (fun k : ℕ => (if 1 ≤ k then a k else (0 : ℝ))) Filter.atTop).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 hb0)
    simpa using this
  have ht := (hfo.sum_range hg0 hgT).tendsto_div_nhds_zero
  have ht' := ht.comp (Filter.tendsto_add_atTop_nat 1)
  have h1 : Filter.Tendsto (fun N : ℕ => 1 + (1 / L) *
      ((∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0) * (b k - L))
        / ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0)))
      Filter.atTop (nhds (1 + (1 / L) * 0)) :=
    tendsto_const_nhds.add (ht'.const_mul _)
  rw [mul_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hgT'.eventually_gt_atTop 0] with N hN
  have e1 : ∑ k ∈ Finset.Icc 1 N, a k * b k
      = (∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0) * (b k - L))
        + L * ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0) := by
    rw [OMA.fab_icc, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  have e2 : ∑ k ∈ Finset.Icc 1 N, a k * L
      = L * ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0) := by
    rw [OMA.fab_icc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [e1, e2]
  generalize (∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0) * (b k - L)) = F
  generalize (∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then a k else 0)) = G at hN
  field_simp
  ring
