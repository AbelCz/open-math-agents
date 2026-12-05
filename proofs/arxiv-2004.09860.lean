import OMAStatements.S_arxiv_2004_09860

-- Problem: Gradient discretization of two-phase flows coupled with mechanical deformation in fractured porous media
-- Upstream: formal-conjectures statements/arxiv-2004.09860.lean:0 (declaration OMA.S_arxiv_2004_09860.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open MeasureTheory Filter Topology intervalIntegral
open scoped NNReal

theorem son16_ftc (S : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L S) (a b : ℝ) :
    ∫ x in a..b, deriv S x = S b - S a := by
  have hc : Continuous S := hL.continuous
  set δ : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by simp only [hδ]; positivity
  have hδt : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall hδ0
  let h : ℕ → ℝ → ℝ := fun n x => (δ n)⁻¹ * (S (x + δ n) - S x)
  have hae : ∀ᵐ x ∂volume, Tendsto (fun n => h n x) atTop (𝓝 (deriv S x)) := by
    filter_upwards [hL.ae_differentiableAt_real] with x hx
    have := hx.hasDerivAt.tendsto_slope_zero_right
    have := this.comp hδt
    simpa [h, Function.comp_def] using this
  have hbd : ∀ n, ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ‖h n x‖ ≤ (L:ℝ) := by
    intro n
    refine Eventually.of_forall fun x _ => ?_
    have h1 : |S (x + δ n) - S x| ≤ L * δ n := by
      have := hL.dist_le_mul (x + δ n) x
      simpa [Real.dist_eq, abs_of_pos (hδ0 n)] using this
    simp only [h, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (hδ0 n)]
    rw [inv_mul_le_iff₀ (hδ0 n)]
    nlinarith [h1]
  have hmeas : ∀ n, AEStronglyMeasurable (h n) (volume.restrict (Set.uIoc a b)) := fun n =>
    (((hc.comp (continuous_id.add continuous_const)).sub hc).const_mul _).aestronglyMeasurable
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := a) (b := b)
    (fun _ => (L:ℝ)) (Eventually.of_forall hmeas) (Eventually.of_forall hbd) intervalIntegrable_const
    (by filter_upwards [hae] with x hx _ using hx)
  -- compute the integrals
  set G : ℝ → ℝ := fun u => ∫ x in (0:ℝ)..u, S x with hG
  have hGd : ∀ u, HasDerivAt G (S u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hint : ∀ n, ∫ x in a..b, h n x = (δ n)⁻¹ * (G (b + δ n) - G b) - (δ n)⁻¹ * (G (a + δ n) - G a) := by
    intro n
    have i1 : IntervalIntegrable (fun x => S (x + δ n)) volume a b :=
      (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    have i2 : IntervalIntegrable S volume a b := hc.intervalIntegrable _ _
    simp only [h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_comp_add_right (fun x => S x) (δ n)]
    have e : ∀ x y, ∫ t in x..y, S t = G y - G x := by
      intro x y
      simp only [hG]
      rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 y) (hc.intervalIntegrable 0 x)]
    rw [e, e]
    ring
  have hlim2 : Tendsto (fun n => ∫ x in a..b, h n x) atTop (𝓝 (S b - S a)) := by
    simp only [hint]
    have t1 : ∀ u, Tendsto (fun n => (δ n)⁻¹ * (G (u + δ n) - G u)) atTop (𝓝 (S u)) := by
      intro u
      have := (hGd u).tendsto_slope_zero_right.comp hδt
      simpa [Function.comp_def] using this
    exact (t1 b).sub (t1 a)
  exact tendsto_nhds_unique hlim hlim2

theorem son16_ii (S : ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L S) (a b : ℝ) :
    IntervalIntegrable (fun z => z * deriv S z) volume a b := by
  rw [intervalIntegrable_iff]
  have hm : Measurable (fun z => z * deriv S z) := measurable_id.mul (measurable_deriv S)
  refine Measure.integrableOn_of_bounded (M := (max |a| |b|) * L) (by simp [measure_Ioc_lt_top.ne]) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun z hz => ?_)
  have hz' : |z| ≤ max |a| |b| := by
    have h1 := Set.uIoc_subset_uIcc hz
    rw [Set.mem_uIcc] at h1
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases abs_cases z with h | h <;> rcases abs_cases a with h' | h' <;> rcases abs_cases b with h'' | h'' <;>
        simp only [le_max_iff] <;> first | (left; linarith) | (right; linarith)
    · rcases abs_cases z with h | h <;> rcases abs_cases a with h' | h' <;> rcases abs_cases b with h'' | h'' <;>
        simp only [le_max_iff] <;> first | (left; linarith) | (right; linarith)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hz' (norm_deriv_le_of_lipschitz hL) (norm_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

open OMA.S_arxiv_2004_09860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hmono hL hrange oc nn nw dt hdt
  intro nc noI wI
  constructor
  · simp only [nc, noI, wI]; ring
  · have hnn : ∀ z, 0 ≤ deriv S z := fun z => hmono.deriv_nonneg
    have hSi : ∀ x y, IntervalIntegrable (deriv S) volume x y := by
      intro x y
      rw [intervalIntegrable_iff]
      refine Measure.integrableOn_of_bounded (M := L) (by simp [measure_Ioc_lt_top.ne]) (measurable_deriv S).aestronglyMeasurable ?_
      exact Eventually.of_forall fun z => by simpa using norm_deriv_le_of_lipschitz (x₀ := z) hL
    have hdiff : capillaryEnergy S nc - capillaryEnergy S oc = ∫ z in oc..nc, z * deriv S z := by
      unfold capillaryEnergy
      rw [← intervalIntegral.integral_interval_sub_left (son16_ii S L hL 0 nc) (son16_ii S L hL 0 oc)]
    have hmain : ∫ z in oc..nc, z * deriv S z ≤ nc * (S nc - S oc) := by
      have hf := son16_ftc S L hL oc nc
      have hc : ∫ z in oc..nc, nc * deriv S z = nc * (S nc - S oc) := by
        rw [intervalIntegral.integral_const_mul, hf]
      rw [← hc]
      rcases le_total oc nc with h | h
      · apply intervalIntegral.integral_mono_on h (son16_ii S L hL _ _) ((hSi _ _).const_mul _)
        intro z hz
        exact mul_le_mul_of_nonneg_right hz.2 (hnn z)
      · have := intervalIntegral.integral_mono_on h ((hSi nc oc).const_mul nc) (son16_ii S L hL nc oc)
          (fun z hz => mul_le_mul_of_nonneg_right hz.1 (hnn z))
        rw [intervalIntegral.integral_symm nc oc, intervalIntegral.integral_symm nc oc]
        linarith
    rw [hdiff]
    simp only [noI]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmain hdt.le
