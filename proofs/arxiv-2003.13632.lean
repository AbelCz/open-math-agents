import OMAStatements.S_arxiv_2003_13632

-- Problem: SLE scaling limits for a Laplacian random growth model
-- Upstream: formal-conjectures statements/arxiv-2003.13632.lean:0 (declaration OMA.S_arxiv_2003_13632.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  have hq : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
    simp only [zero_add, Real.exp_zero, smul_eq_mul] at this
    refine this.congr (fun c => ?_)
    rw [div_eq_inv_mul]
  have hr : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
    have h := ((Real.continuous_sqrt.tendsto 1).comp hq)
    simp only [Real.sqrt_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
    simp [Function.comp, Real.sqrt_div this]
  have hs : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Continuous (fun c : ℝ => Real.sqrt (Real.exp c - 1)) :=
        Real.continuous_sqrt.comp (Real.continuous_exp.sub continuous_const)
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with c hc
      have hc' : (0 : ℝ) < c := hc
      have : 1 < Real.exp c := Real.one_lt_exp_iff.2 hc'
      exact (Real.sqrt_pos.2 (by linarith)).ne'
  have hat : Tendsto (fun t : ℝ => Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
    simp only [zero_add, Real.arctan_zero, smul_eq_mul] at this
    norm_num at this
    refine this.congr (fun t => ?_)
    rw [div_eq_inv_mul]
  have hs0 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝 0) :=
    hs.mono_right nhdsWithin_le_nhds
  constructor
  · have h := (hat.comp hs).mul hr
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have : 1 < Real.exp c := Real.one_lt_exp_iff.2 hc'
    have hs' : Real.sqrt (Real.exp c - 1) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc').ne'
    simp only [Function.comp, OMA.S_arxiv_2003_13632.baseAngle]
    field_simp
  · have h2 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun c : ℝ => Real.sqrt (Real.exp c)) :=
        Real.continuous_sqrt.comp Real.continuous_exp
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simp only [Real.exp_zero, Real.sqrt_one] at h
      simpa using hs0.add h
    have h := hr.mul h2
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have hc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc').ne'
    simp only [OMA.S_arxiv_2003_13632.slitLength]
    field_simp


