import OMAStatements.S_arxiv_2408_09910

-- Problem: On the dynamics of rotating rank-one strange attractors families
-- Upstream: formal-conjectures statements/arxiv-2408.09910.lean:0 (declaration OMA.S_arxiv_2408_09910.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem son70_net (a : ℝ) (ha : Irrational (a / (2 * Real.pi))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ x : OMA.S_arxiv_2408_09910.Circle, ∃ k : ℤ, |k| < M ∧ dist (k • (a : OMA.S_arxiv_2408_09910.Circle)) x < δ := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hd : DenseRange (· • (a : OMA.S_arxiv_2408_09910.Circle) : ℤ → OMA.S_arxiv_2408_09910.Circle) := AddCircle.denseRange_zsmul_coe_iff.mpr ha
  have hcov : (Set.univ : Set OMA.S_arxiv_2408_09910.Circle) ⊆ ⋃ k : ℤ, Metric.ball (k • (a : OMA.S_arxiv_2408_09910.Circle)) δ := by
    intro x _
    obtain ⟨k, hk⟩ := hd.exists_dist_lt x hδ
    exact Set.mem_iUnion.mpr ⟨k, by simpa [Metric.mem_ball, dist_comm] using hk⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  refine ⟨(s.sup (fun k => k.natAbs)) + 1, fun x => ?_⟩
  obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine ⟨k, ?_, by simpa [Metric.mem_ball, dist_comm] using hx⟩
  have : k.natAbs ≤ s.sup (fun k => k.natAbs) := Finset.le_sup (f := fun k : ℤ => k.natAbs) hk
  push_cast
  have h2 : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
  omega


theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have huc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuous_iff.mp huc τ hτ
  obtain ⟨M, hM⟩ := son70_net a ha δ hδ
  have key : ∀ r s : OMA.S_arxiv_2408_09910.Circle, ∀ n0 : ℕ, ∃ n : ℕ, n0 < n ∧ n ≤ n0 + 2 * M ∧
      dist (e (r + n • (a : OMA.S_arxiv_2408_09910.Circle))) s < τ := by
    intro r s n0
    obtain ⟨k, hk, hd⟩ := hM (e.symm s - r - ((n0 + M : ℕ) : ℤ) • (a : OMA.S_arxiv_2408_09910.Circle))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = n0 + M + k := ⟨(n0 + M + k).toNat, by
      have := abs_lt.mp hk; omega⟩
    have hk' := abs_lt.mp hk
    refine ⟨n, by omega, by omega, ?_⟩
    have h1 : r + n • (a : OMA.S_arxiv_2408_09910.Circle) = e.symm s + (k • (a : OMA.S_arxiv_2408_09910.Circle) - (e.symm s - r - ((n0 + M : ℕ) : ℤ) • (a : OMA.S_arxiv_2408_09910.Circle))) := by
      rw [← natCast_zsmul, hn]
      push_cast
      rw [add_smul, add_smul]
      abel
    have h2 : dist (r + n • (a : OMA.S_arxiv_2408_09910.Circle)) (e.symm s) < δ := by
      rw [h1, dist_eq_norm]
      simpa [dist_eq_norm] using hd
    have := hδe h2
    simpa using this
  refine ⟨2 * M + 1, fun r s => ?_⟩
  choose g hg1 hg2 hg3 using key r s
  have hv : ∀ j, g^[j + 1 + 1] 0 = g (g^[j + 1] 0) := fun j => Function.iterate_succ_apply' g (j + 1) 0
  have hv0 : g^[0 + 1] 0 = g 0 := by simp
  refine ⟨fun j => g^[j + 1] 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hv0]; exact hg1 0
  · simp only [hv0]; have := hg2 0; omega
  · apply strictMono_nat_of_lt_succ
    intro j
    simp only [hv]
    exact hg1 _
  · intro j
    simp only [hv]
    have := hg2 (g^[j + 1] 0)
    omega
  · intro j
    cases j with
    | zero => simp only [hv0]; exact hg3 0
    | succ j => simp only [hv]; exact hg3 _
