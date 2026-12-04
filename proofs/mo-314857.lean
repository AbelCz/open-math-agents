import OMAStatements.S_mo_314857

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hc h x
  have h0 : u 0 = 0 := by
    have := h 2 (by norm_num) 0
    rw [smul_zero] at this
    ext i
    have h2 := congrFun this i
    simp at h2
    simp
    linarith
  have hx : ∀ c : ℝ, 0 < c → u x = c • u (c • x) := by
    intro c hc0
    have := h c hc0 x
    rw [this, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  have ht : Filter.Tendsto (fun c : ℝ => c • u (c • x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0:ℝ) • u 0)) := by
    have h1 : Filter.Tendsto (fun c : ℝ => c • x) (nhds 0) (nhds ((0:ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 0
    have h2 : Filter.Tendsto (fun c : ℝ => u (c • x)) (nhds 0) (nhds (u 0)) := by
      have : (0:ℝ) • x = 0 := zero_smul _ _
      rw [this] at h1
      exact hc.tendsto.comp h1
    exact (continuous_id.tendsto 0).smul h2 |>.mono_left nhdsWithin_le_nhds
  have hconst : Filter.Tendsto (fun c : ℝ => c • u (c • x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (u x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with c hc0 using hx c hc0
  have := tendsto_nhds_unique hconst ht
  rw [this, h0, smul_zero]
