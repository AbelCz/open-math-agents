import OMAStatements.S_arxiv_2303_02564

-- Problem: Supercloseness of finite element method for a singularly perturbed convection-diffusion problem on Bakhvalov-type mesh in 2D
-- Upstream: formal-conjectures statements/arxiv-2303.02564.lean:0 (declaration OMA.S_arxiv_2303_02564.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2303_02564 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨hα0, hα1⟩ := hα
  have hg : (0:ℝ) < grading := by unfold grading; norm_num
  refine ⟨grading / β * (Real.log 3 + 1 / α), by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hN0 : (0:ℝ) < N := by
    have : (4:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hs1 : 1 ≤ ((N:ℝ) * ε)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]
    calc (N:ℝ) * ε ≤ (N:ℝ) * (N:ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hN0.ne'
  set s := ((N:ℝ) * ε)⁻¹ with hs
  have hs0 : 0 < s := by linarith
  have hε1 : ε ≤ 1 := by
    have : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have : (4:ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    linarith
  have hD : 1 - 2 * (1 - ε) * (1 / 2 - (N:ℝ)⁻¹) = ε + 2 * (1 - ε) / N := by
    field_simp; ring
  have hE : 1 - 2 * (1 - ε) * (1 / 2) = ε := by ring
  unfold xLayer
  rw [hD, hE]
  have hDpos : 0 < ε + 2 * (1 - ε) / N := by
    have : 0 ≤ 2 * (1 - ε) / N := by
      apply div_nonneg <;> linarith
    linarith
  have hratio : (ε + 2 * (1 - ε) / N) / ε ≤ 3 * s := by
    have e : (ε + 2 * (1 - ε) / N) / ε = 1 + 2 * (1 - ε) * s := by
      rw [hs]; field_simp
    rw [e]
    nlinarith
  have hlog : Real.log (ε + 2 * (1 - ε) / N) - Real.log ε ≤ Real.log 3 + Real.log s := by
    rw [← Real.log_div hDpos.ne' hε.ne', ← Real.log_mul (by norm_num) hs0.ne']
    exact Real.log_le_log (by positivity) hratio
  have hls : Real.log s ≤ s ^ α / α := Real.log_le_rpow_div hs0.le hα0
  have hsa : 1 ≤ s ^ α := Real.one_le_rpow hs1 hα0.le
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hb : Real.log (ε + 2 * (1 - ε) / N) - Real.log ε ≤ (Real.log 3 + 1 / α) * s ^ α := by
    have : 1 / α * s ^ α = s ^ α / α := by ring
    nlinarith
  have hrhs : ε ^ (1 - α) * (N:ℝ) ^ (-α) = ε * s ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one, hs, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), Real.mul_rpow hN0.le hε.le]
    ring
  have hlhs : -(grading * ε / β) * Real.log ε - -(grading * ε / β) * Real.log (ε + 2 * (1 - ε) / N)
      = (grading * ε / β) * (Real.log (ε + 2 * (1 - ε) / N) - Real.log ε) := by ring
  rw [hlhs]
  calc (grading * ε / β) * (Real.log (ε + 2 * (1 - ε) / N) - Real.log ε)
      ≤ (grading * ε / β) * ((Real.log 3 + 1 / α) * s ^ α) := by gcongr
    _ = grading / β * (Real.log 3 + 1 / α) * ε ^ (1 - α) * (N:ℝ) ^ (-α) := by rw [mul_assoc (grading / β * (Real.log 3 + 1 / α)), hrhs]; ring


