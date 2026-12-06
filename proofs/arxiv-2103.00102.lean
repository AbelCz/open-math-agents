import OMAStatements.S_arxiv_2103_00102

-- Problem: A characterization of the product of the rational numbers and complete Erdős space
-- Upstream: formal-conjectures statements/arxiv-2103.00102.lean:0 (declaration OMA.S_arxiv_2103_00102.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2103_00102 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hunion hpos hF1 hlim hcont
  have hbound : ∀ n, ∀ y ∈ V n, |Real.log (α y)| ≤ logBound α (V n) := by
    intro n y hy
    have hcomp : IsCompact (V n) := (hV n).1.isClosed.isCompact
    have hc : ContinuousOn (fun x => |Real.log (α x)|) (V n) :=
      ((hcont n).log (fun x _ => (hpos x).ne')).abs
    have hbdd : BddAbove (insert 0 ((fun x => |Real.log (α x)|) '' V n)) :=
      (hcomp.image_of_continuousOn hc).bddAbove.insert 0
    exact le_csSup hbdd (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  have hFV : ∀ n, ∀ x ∈ F, x ∉ V n := by
    intro n x hx hxV
    have : x ∈ ⋃ n, V n := Set.mem_iUnion.2 ⟨n, hxV⟩
    rw [hunion] at this
    exact this hx
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · have hlog : Tendsto (fun y => Real.log (α y)) (𝓝 x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 := (Metric.tendsto_nhds.1 hlim) ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 h0
      have hU : IsOpen (⋂ n ∈ Finset.range N, (V n)ᶜ) :=
        isOpen_biInter_finset (fun n _ => (hV n).1.isClosed.isOpen_compl)
      have hxU : x ∈ ⋂ n ∈ Finset.range N, (V n)ᶜ := by
        simp only [Set.mem_iInter]
        intro n _
        exact hFV n x hx
      filter_upwards [hU.mem_nhds hxU] with y hy
      by_cases hyF : y ∈ F
      · simp [hF1 y hyF]; exact hε
      · have : y ∈ ⋃ n, V n := by rw [hunion]; exact hyF
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 this
        have hmN : N ≤ m := by
          by_contra hlt
          push Not at hlt
          simp only [Set.mem_iInter] at hy
          exact hy m (Finset.mem_range.2 hlt) hm
        have h1 := hN m hmN
        have h2 := hbound m y hm
        rw [Real.dist_eq, sub_zero] at h1 ⊢
        exact lt_of_le_of_lt (h2.trans (le_abs_self _)) h1
    have := (Real.continuous_exp.tendsto 0).comp hlog
    rw [Real.exp_zero] at this
    have hα : α x = 1 := hF1 x hx
    rw [ContinuousAt, hα]
    refine this.congr (fun y => ?_)
    simp only [Function.comp]
    exact Real.exp_log (hpos y)
  · have : x ∈ ⋃ n, V n := by rw [hunion]; exact hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 this
    exact (hcont m).continuousAt ((hV m).1.isOpen.mem_nhds hm)
