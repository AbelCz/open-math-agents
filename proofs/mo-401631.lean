import OMAStatements.S_mo_401631
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv0 : v 0 = 1 := by simp [v]
  have hlim : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    have : ∀ᶠ x in 𝓝[>] (0:ℝ), v x = 1 / 2 := by
      have h : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioo (0:ℝ) Real.pi :=
        Ioo_mem_nhdsGT Real.pi_pos
      filter_upwards [h] with x hx
      have : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      simp [v, this]
      norm_num
    exact tendsto_const_nhds.congr' (this.mono fun x hx => hx.symm)
  refine ⟨Real.lipschitzWith_sin, fun x => Real.abs_sin_le_one x, hv0, hlim, ?_⟩
  intro hc
  have h1 : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hv0] at h1
  have := tendsto_nhds_unique hlim h1
  norm_num at this
