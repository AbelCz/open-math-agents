import OMAStatements.S_arxiv_2205_00730

-- Problem: Sharp bounds on the height of K-semistable Fano varieties I, the toric case
-- Upstream: formal-conjectures statements/arxiv-2205.00730.lean:0 (declaration OMA.S_arxiv_2205_00730.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hbdd
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, F p t ≤ ⨆ p, F p t := fun t ht p => le_ciSup (hbdd t ht) p
  have hg : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => ⨆ p, F p t) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    apply ciSup_le
    intro p
    have h := (hconv p).2 hx hy ha hb hab
    have hx' := hle x hx p
    have hy' := hle y hy p
    simp only [smul_eq_mul] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      (⨆ p, F p t) ≤ (1 - t) * (⨆ p, F p 0) + t * (⨆ p, F p 1) := by
    intro t ht
    have h := hg.2 h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
    exact h
  have hend : ∀ x0 ∈ Icc (0 : ℝ) 1,
      (1 - x0) * (⨆ p, F p 0) + x0 * (⨆ p, F p 1) = (⨆ p, F p x0) →
      ContinuousWithinAt (fun t => ⨆ p, F p t) (Icc 0 1) x0 := by
    intro x0 hx0 heq
    unfold ContinuousWithinAt
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup ha
      have hc : ContinuousWithinAt (F p) (Icc 0 1) x0 := hcont p x0 hx0
      have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] x0, a < F p t := hc.eventually (lt_mem_nhds hp)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htI
      exact lt_of_lt_of_le ht (hle t htI p)
    · intro b hb
      have hc : Continuous (fun t : ℝ => (1 - t) * (⨆ p, F p 0) + t * (⨆ p, F p 1)) := by
        fun_prop
      have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] x0,
          (1 - t) * (⨆ p, F p 0) + t * (⨆ p, F p 1) < b := by
        have hcw := hc.continuousAt.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := x0)
        have hlt : (1 - x0) * (⨆ p, F p 0) + x0 * (⨆ p, F p 1) < b := by rw [heq]; exact hb
        exact Tendsto.eventually (p := fun y => y < b) hcw (gt_mem_nhds hlt)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htI
      exact lt_of_le_of_lt (hbound t htI) ht
  have hint : ContinuousOn (fun t => ⨆ p, F p t) (Ioo (0 : ℝ) 1) :=
    (hg.subset Ioo_subset_Icc_self (convex_Ioo 0 1)).continuousOn isOpen_Ioo
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]
    exact hend 0 h0 (by ring)
  rcases hx.2.eq_or_lt with h' | h'
  · rw [h']
    exact hend 1 h1 (by ring)
  · exact ((hint x ⟨h, h'⟩).continuousAt (Ioo_mem_nhds h h')).continuousWithinAt
