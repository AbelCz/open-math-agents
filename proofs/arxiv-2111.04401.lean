import OMAStatements.S_arxiv_2111_04401

-- Problem: An optimally convergent smooth blended B-spline construction for semi-structured quadrilateral and hexahedral meshes
-- Upstream: formal-conjectures statements/arxiv-2111.04401.lean:0 (declaration OMA.S_arxiv_2111_04401.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth hc hpoly hsm hsum wB wQ
  choose P hP using hpoly
  have hind : ∀ (s : Finset (Fin n)),
      (Set.Icc (0:ℝ) 1).indicator (fun x => ∑ i ∈ s, B i x) =
        fun x => ∑ i ∈ s, (Set.Icc (0:ℝ) 1).indicator (B i) x := by
    intro s
    funext x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1 <;> simp [Set.indicator, hx]
  have hts : ∀ (s : Finset (Fin n)), tsupport (fun x => ∑ i ∈ s, (Set.Icc (0:ℝ) 1).indicator (B i) x) ⊆
      ⋃ i ∈ (↑s : Set (Fin n)), tsupport ((Set.Icc (0:ℝ) 1).indicator (B i)) := by
    intro s
    refine closure_minimal ?_ ?_
    · intro x hx
      simp only [Set.mem_iUnion]
      by_contra hcon
      push Not at hcon
      apply hx
      refine Finset.sum_eq_zero (fun i hi => ?_)
      by_contra hne
      exact hcon i hi (subset_tsupport _ hne)
    · exact (s.finite_toSet.isClosed_biUnion (fun i _ => isClosed_tsupport _))
  have hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, wQ x = ∑ i ∈ smoothᶜ, B i x := by
    intro x hx
    have h := hsum x hx
    rw [← Finset.sum_add_sum_compl smooth] at h
    show 1 - ∑ i ∈ smooth, B i x = _
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffOn.sum (fun i hi => hsm i hi)
  · exact contDiffOn_const.sub (ContDiffOn.sum (fun i hi => hsm i hi))
  · intro j
    refine ⟨∑ i ∈ smooth, P i j, fun x hx => ?_⟩
    show wB x = Polynomial.eval x (∑ i ∈ smooth, P i j)
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl (fun i _ => hP i j hx)
  · intro j
    refine ⟨1 - ∑ i ∈ smooth, P i j, fun x hx => ?_⟩
    show 1 - ∑ i ∈ smooth, B i x = Polynomial.eval x (1 - ∑ i ∈ smooth, P i j)
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
    rw [Finset.sum_congr rfl (fun i _ => hP i j hx)]
  · show tsupport ((Set.Icc (0:ℝ) 1).indicator (fun x => ∑ i ∈ smooth, B i x)) ⊆ _
    rw [hind]
    exact hts smooth
  · have : (Set.Icc (0:ℝ) 1).indicator wQ = fun x => ∑ i ∈ smoothᶜ, (Set.Icc (0:ℝ) 1).indicator (B i) x := by
      funext x
      by_cases hx : x ∈ Set.Icc (0:ℝ) 1
      · simp only [Set.indicator_of_mem hx, hQ x hx]
      · simp [Set.indicator, hx]
    rw [this]
    simpa using hts smoothᶜ
  · intro x _
    show ∑ i ∈ smooth, B i x + (1 - ∑ i ∈ smooth, B i x) = 1
    ring


