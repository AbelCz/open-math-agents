import OMAStatements.S_mo_433664
import Mathlib

open Filter
open scoped Topology

open OMA.S_mo_433664 in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hcont : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
    simpa using this.tendsto 0
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.pi * Real.sqrt (t * (1 - t)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr this)
  have h2 : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, hpos⟩
  have := tendsto_inv_nhdsGT_zero.comp h2
  simpa [Function.comp_def, one_div] using this
