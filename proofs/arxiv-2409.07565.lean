import OMAStatements.S_arxiv_2409_07565

-- Problem: Bootstrapping the critical behavior of multi-matrix models
-- Upstream: formal-conjectures statements/arxiv-2409.07565.lean:0 (declaration OMA.S_arxiv_2409_07565.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Aux2409

open Filter OMA.S_arxiv_2409_07565
open scoped Topology

lemma part1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (h : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
        singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
        singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  unfold doubleAction singleAction
  rw [smul_pow, smul_pow, smul_pow, smul_pow]
  simp only [map_smul, smul_eq_mul]
  have hc2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc4 : (Real.sqrt 2)⁻¹ ^ 4 = 1 / 4 := by
    have : (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 := by ring
    rw [this, hc2]; norm_num
  rw [hc2, hc4]
  have r2 : (A + B) ^ 2 + (A - B) ^ 2 = (A ^ 2 + B ^ 2) + (A ^ 2 + B ^ 2) := by
    simp only [pow_two, mul_add, add_mul, mul_sub, sub_mul]; abel
  have r4 : (A + B) ^ 4 + (A - B) ^ 4 =
      (A ^ 4 + B ^ 4 + A * A * B * B + A * B * A * B + A * B * B * A + B * A * A * B
        + B * A * B * A + B * B * A * A) +
      (A ^ 4 + B ^ 4 + A * A * B * B + A * B * A * B + A * B * B * A + B * A * A * B
        + B * A * B * A + B * B * A * A) := by
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; abel
  have h1 : tr (A * B * B * A) = tr (A ^ 2 * B ^ 2) := by
    rw [h (A * B * B) A]; congr 1; simp only [pow_two, mul_assoc]
  have h3 : tr (B * B * A * A) = tr (A ^ 2 * B ^ 2) := by
    rw [show B * B * A * A = (B * B) * (A * A) by simp only [mul_assoc], h]
    simp only [pow_two]
  have h2 : tr (B * A * A * B) = tr (A ^ 2 * B ^ 2) := by
    rw [h (B * A * A) B, show B * (B * A * A) = (B * B) * (A * A) by simp only [mul_assoc], h]
    simp only [pow_two]
  have h4 : tr (A * A * B * B) = tr (A ^ 2 * B ^ 2) := by
    congr 1; simp only [pow_two, mul_assoc]
  have h5 : tr (B * A * B * A) = tr (A * B * A * B) := by
    rw [h (B * A * B) A]; congr 1; simp only [mul_assoc]
  have e2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, r2, map_add]; ring
  have e4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
      2 * (tr (A ^ 4 + B ^ 4) + 4 * tr (A ^ 2 * B ^ 2) + 2 * tr (A * B * A * B)) := by
    rw [← map_add, r4]
    simp only [map_add]
    rw [h1, h2, h3, h4, h5]; ring
  linear_combination (-1 / 4 : ℝ) * e2 - (g / 8) * e4

lemma part2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  unfold critical at hg
  unfold freeEnergyDerivative secondMoment
  have hpos : 0 < 1 + 24 * g := by linarith
  have hs : 0 < Real.sqrt (1 + 24 * g) := Real.sqrt_pos.mpr hpos
  have hs2 : Real.sqrt (1 + 24 * g) ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos.le
  simp only []
  generalize Real.sqrt (1 + 24 * g) = s at hs hs2
  have hgs : g = (s ^ 2 - 1) / 24 := by linarith
  have hne : s ^ 2 - 1 ≠ 0 := by
    intro h0; apply hg0; rw [hgs, h0]; simp
  have h1 : 1 + s ≠ 0 := by positivity
  rw [hgs]
  field_simp
  ring

lemma sqrt_tendsto : Tendsto (fun h : ℝ => Real.sqrt (24 * h)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun h : ℝ => Real.sqrt (24 * h) := by fun_prop
  have := hc.tendsto 0
  simp only [mul_zero, Real.sqrt_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma lim_aux (P orig : ℝ → ℝ) (L : ℝ) (hP : ContinuousAt P 0) (hL : P 0 = L)
    (heq : ∀ h : ℝ, 0 < h → orig h = P (Real.sqrt (24 * h))) :
    Tendsto orig (𝓝[>] 0) (𝓝 L) := by
  have := hP.tendsto.comp sqrt_tendsto
  rw [hL] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (heq h hh).symm

lemma fed_eq (h : ℝ) : freeEnergyDerivative (critical + h) =
    (-4 * (1 + 3 * Real.sqrt (24 * h))) / (1 + Real.sqrt (24 * h)) ^ 3 := by
  unfold freeEnergyDerivative critical
  have : 1 + 24 * (-1 / 24 + h) = 24 * h := by ring
  simp only [this]

lemma facts (h : ℝ) (hh : 0 < h) : 0 < Real.sqrt (24 * h) ∧
    Real.sqrt h = Real.sqrt (24 * h) / Real.sqrt 24 ∧ h = Real.sqrt (24 * h) ^ 2 / 24 := by
  have hk : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
  · rw [eq_div_iff hk.ne', Real.sqrt_mul (by norm_num)]; ring
  · rw [Real.sq_sqrt (by positivity)]; ring

lemma limF : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 (-4)) := by
  apply lim_aux (fun s => (-4 * (1 + 3 * s)) / (1 + s) ^ 3)
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · norm_num
  · intro h _; exact fed_eq h

lemma part4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) := by
  apply lim_aux (fun s => Real.sqrt 24 * (12 * s + 4 * s ^ 2) / (1 + s) ^ 3)
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · norm_num
  · intro h hh
    obtain ⟨hs, h1, -⟩ := facts h hh
    have hk : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
    rw [fed_eq, h1]
    generalize Real.sqrt (24 * h) = s at hs
    generalize Real.sqrt 24 = k at hk
    have : 1 + s ≠ 0 := by positivity
    field_simp
    ring

lemma part5 : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  apply lim_aux (fun s => 24 * Real.sqrt 24 * (-32 - 36 * s - 12 * s ^ 2) / (1 + s) ^ 3)
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  · norm_num; ring
  · intro h hh
    obtain ⟨hs, h1, h2⟩ := facts h hh
    have hk : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
    rw [fed_eq, h1]
    have h3 : (288 : ℝ) * h = 12 * Real.sqrt (24 * h) ^ 2 := by linarith
    have h4 : h * (Real.sqrt (24 * h) / Real.sqrt 24) =
        Real.sqrt (24 * h) ^ 2 / 24 * (Real.sqrt (24 * h) / Real.sqrt 24) := by
      congr 1
    rw [h3, h4]
    generalize Real.sqrt (24 * h) = s at hs
    generalize Real.sqrt 24 = k at hk
    have : 1 + s ≠ 0 := by positivity
    field_simp
    ring

lemma part3 (c d : ℝ) (hG : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have hsq : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := hG.mul hsq
  have h2 : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h) - c) (𝓝[>] 0)
      (𝓝 (d * 0)) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    exact div_mul_cancel₀ _ this
  have h3 := limF.sub_const c
  have h4 := tendsto_nhds_unique h2 h3
  have hc : c = -4 := by linarith
  refine ⟨hc, ?_⟩
  subst hc
  have h5 : (fun h : ℝ => (freeEnergyDerivative (critical + h) - -4) / Real.sqrt h) =
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h) := by
    funext h; rw [sub_neg_eq_add]
  rw [h5] at hG
  exact tendsto_nhds_unique hG part4

end OMA.Aux2409

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  exact ⟨fun tr h g A B => OMA.Aux2409.part1 tr h g A B, OMA.Aux2409.part2,
    OMA.Aux2409.part3, OMA.Aux2409.part4, OMA.Aux2409.part5⟩
