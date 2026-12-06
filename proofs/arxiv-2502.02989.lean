import OMAStatements.S_arxiv_2502_02989

-- Problem: Fractal curvatures and short-time asymptotics of heat content
-- Upstream: formal-conjectures statements/arxiv-2502.02989.lean:0 (declaration OMA.S_arxiv_2502_02989.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2502_02989 Filter Topology Asymptotics in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ hd hz hM hlim
  have hα : 0 < (n : ℝ) - d := by linarith
  set α : ℝ := (n : ℝ) - d with hαdef
  have hz' : Filter.Tendsto (fun r : ℝ => z * r) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Filter.Tendsto (fun r : ℝ => z * r) (nhds 0) (nhds (z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have hg2 := hlim.comp hz'
  have h0 : Filter.Tendsto (fun r : ℝ => z ^ α * (sausageVolume Ω (z * r) / (z * r) ^ α -
      sausageVolume Ω r / r ^ α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (hg2.sub hlim).const_mul (z ^ α)
    simpa using this
  have hlit := (Asymptotics.isLittleO_one_iff ℝ).mpr h0
  have h1 := (Asymptotics.isBigO_refl (fun r : ℝ => r ^ α) (nhdsWithin 0 (Set.Ioi 0))).mul_isLittleO hlit
  refine h1.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hzr : (z * r) ^ α = z ^ α * r ^ α := Real.mul_rpow hz.le hr'.le
    have hp1 : 0 < r ^ α := Real.rpow_pos_of_pos hr' α
    have hp2 : 0 < z ^ α := Real.rpow_pos_of_pos hz α
    rw [hzr]
    field_simp
  · filter_upwards with r
    simp


