import OMAStatements.S_arxiv_2212_11995

-- Problem: Bethe subalgebras in Yangians and Kirillov-Reshetikhin crystals
-- Upstream: formal-conjectures statements/arxiv-2212.11995.lean:0 (declaration OMA.S_arxiv_2212_11995.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995.main := by
  intro W _ _ _ d _hd P Q hP a
  have hap : ∀ b : W, Tendsto (fun n => (P n).val.starProjection b) atTop (𝓝 (Q.val.starProjection b)) :=
    fun b => ((ContinuousLinearMap.apply ℂ W b).continuous.tendsto _).comp hP
  constructor
  · intro ha
    refine ⟨fun n => (P n).val.starProjection a, fun n => Submodule.starProjection_apply_mem _ _, ?_⟩
    have := hap a
    rwa [Submodule.starProjection_eq_self_iff.mpr ha] at this
  · rintro ⟨x, hx, hxa⟩
    have h1 : Tendsto (fun n => (P n).val.starProjection (x n)) atTop (𝓝 (Q.val.starProjection a)) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (Q.val.starProjection, a)).comp (hP.prodMk_nhds hxa)
    have h2 : (fun n => (P n).val.starProjection (x n)) = x := by
      funext n
      exact Submodule.starProjection_eq_self_iff.mpr (hx n)
    rw [h2] at h1
    have := tendsto_nhds_unique hxa h1
    rw [this]
    exact Submodule.starProjection_apply_mem _ _


