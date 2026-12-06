import OMAStatements.S_arxiv_2106_08084

-- Problem: Asymptotic analysis of domain decomposition for optimal transport
-- Upstream: formal-conjectures statements/arxiv-2106.08084.lean:0 (declaration OMA.S_arxiv_2106_08084.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2106_08084 Filter MeasureTheory Metric Set in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hcm : MeasurableSet (cube d) := by
    have : cube d = ⋂ i, (fun x : Space d => x i) ⁻¹' Set.Icc (0:ℝ) 1 := by
      ext x; simp [cube]
    rw [this]
    refine (isClosed_iInter fun i => isClosed_Icc.preimage ?_).measurableSet
    fun_prop
  have hg : Integrable ((cube d).indicator f) volume := (integrable_indicator_iff hcm).2 hf
  have H1 := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure (Space d)))
    hg.locallyIntegrable 1
  have H2 := ae_restrict_mem (μ := (volume : Measure (Space d))) hcm
  filter_upwards [ae_restrict_of_ae H1, H2] with x hx hxc
  have hlp : LebesguePointOnCube f x := by
    refine @hx ℝ (𝓝[>] (0:ℝ)) (fun _ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using hr.le)
  refine ⟨hlp, ?_⟩
  rintro E hE ⟨a, r, ha, hr, hrE⟩
  set g := (cube d).indicator f with hgdef
  have hgx : g x = f x := Set.indicator_of_mem hxc f
  have hrpos : ∀ n, 0 < r n := fun n => (hrE n).1
  have hconv : Tendsto (fun n => ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume) atTop (𝓝 0) :=
    hlp.comp (tendsto_nhdsWithin_iff.2 ⟨hr, Filter.Eventually.of_forall hrpos⟩)
  have hbound : ∀ n, ‖⨍ y in E n, f y ∂volume - f x‖ ≤
      a⁻¹ * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
    intro n
    have hEm : MeasurableSet (E n) := (hE n).1
    have hBpos : 0 < volume.real (ball x (r n)) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ (hrpos n)).ne' (measure_ball_lt_top).ne
    have hCB : volume.real (closedBall x (r n)) = volume.real (ball x (r n)) := by
      simp only [Measure.real]
      rw [Measure.addHaar_closedBall_eq_addHaar_ball]
    have hEfin : volume (E n) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ball_lt_top (x := x) (r := r n)).ne
        (measure_mono (hrE n).2.1)
    have hEpos : 0 < volume.real (E n) := lt_of_lt_of_le (mul_pos ha hBpos) (hrE n).2.2
    have hgint : Integrable g volume := hg
    have hCfin : volume (closedBall x (r n)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hint : IntegrableOn (fun y => ‖g y - g x‖) (closedBall x (r n)) volume :=
      (hgint.integrableOn.sub (integrableOn_const hCfin)).norm
    have hgE : IntegrableOn g (E n) volume := hgint.integrableOn
    have hcE : IntegrableOn (fun _ : Space d => g x) (E n) volume := integrableOn_const hEfin
    have e1 : ⨍ y in E n, f y ∂volume = (volume.real (E n))⁻¹ • ∫ y in E n, g y ∂volume := by
      rw [setAverage_eq]
      congr 1
      exact setIntegral_congr_fun hEm (fun y hy => (Set.indicator_of_mem ((hE n).2 hy) f).symm)
    have e2 : f x = (volume.real (E n))⁻¹ • ∫ y in E n, g x ∂volume := by
      rw [setIntegral_const, smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hEpos.ne', one_mul, hgx]
    have e3 : ⨍ y in E n, f y ∂volume - f x =
        (volume.real (E n))⁻¹ • ∫ y in E n, (g y - g x) ∂volume := by
      rw [integral_sub hgE hcE, smul_sub, ← e1, ← e2]
    have e4 : ‖⨍ y in E n, f y ∂volume - f x‖ ≤
        (volume.real (E n))⁻¹ * ∫ y in E n, ‖g y - g x‖ ∂volume := by
      rw [e3, norm_smul, norm_inv, Real.norm_of_nonneg (show 0 ≤ volume.real (E n) from ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 ENNReal.toReal_nonneg)
    have e5 : ∫ y in E n, ‖g y - g x‖ ∂volume ≤ ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
      refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => norm_nonneg _) ?_
      exact Filter.Eventually.of_forall (fun y hy => ball_subset_closedBall ((hrE n).2.1 hy))
    have e6 : 0 ≤ ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume :=
      setIntegral_nonneg measurableSet_closedBall (fun y _ => norm_nonneg _)
    have e7 : (volume.real (E n))⁻¹ ≤ a⁻¹ * (volume.real (closedBall x (r n)))⁻¹ := by
      rw [hCB, ← mul_inv]
      exact inv_anti₀ (mul_pos ha hBpos) (hrE n).2.2
    calc _ ≤ _ := e4
      _ ≤ (volume.real (E n))⁻¹ * ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume :=
          mul_le_mul_of_nonneg_left e5 (inv_nonneg.2 ENNReal.toReal_nonneg)
      _ ≤ (a⁻¹ * (volume.real (closedBall x (r n)))⁻¹) * ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume :=
          mul_le_mul_of_nonneg_right e7 e6
      _ = _ := by rw [setAverage_eq, smul_eq_mul]; ring
  have hfin := (hconv.const_mul a⁻¹)
  rw [mul_zero] at hfin
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) hbound hfin
