import OMAStatements.S_mo_458817

-- Problem: Derivative of a functional involving integral and level set
-- Upstream: formal-conjectures statements/mo-458817.lean:0 (declaration OMA.S_mo_458817.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have h0 : F 0 = 1 := by simp [F]
  refine ⟨h0, fun hc => ?_⟩
  have hF : ∀ t : ℝ, t ≠ 0 → F t = 0 := by intro t ht; simp [F, ht]
  have := hc.tendsto
  rw [h0] at this
  have h2 : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
    this.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hF t ht).symm)
  have := tendsto_nhds_unique h2 h3
  norm_num at this
