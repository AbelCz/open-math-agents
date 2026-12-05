import OMAStatements.S_mo_314857
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hc h x
  have h0 : u 0 = 0 := by
    have := h 2 (by norm_num) 0
    rw [smul_zero] at this
    have h2 : u 0 = (2⁻¹ : ℝ) • u 0 := this
    have h3 : (1 - (2⁻¹ : ℝ)) • u 0 = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · norm_num at h4
    · exact h4
  have hcx : Tendsto (fun c : ℝ => c • x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun c : ℝ => c • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun c : ℝ => u (c • x)) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto.comp hcx
    rwa [h0] at this
  have hlim : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] 0) (𝓝 ((0 : ℝ) • (0 : Fin 3 → ℝ))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hu
  rw [zero_smul] at hlim
  have hconst : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] 0) (𝓝 (u x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc0
    have hc0 : (0 : ℝ) < c := hc0
    rw [h c hc0 x, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  exact tendsto_nhds_unique hconst hlim
