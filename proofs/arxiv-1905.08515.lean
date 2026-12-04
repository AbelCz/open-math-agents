import OMAStatements.S_arxiv_1905_08515
import Mathlib
-- Credit: @AbelCz
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem half_gauss {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Ioi (0:ℝ), gaussianPDFReal 0 v x = 1 / 2 := by
  have h1 := integral_gaussianPDFReal_eq_one 0 hv
  have h2 : (fun x => gaussianPDFReal 0 v x) = fun x => gaussianPDFReal 0 v |x| := by
    ext x; simp [gaussianPDFReal, sq_abs]
  rw [h2, integral_comp_abs (f := fun x => gaussianPDFReal 0 v x)] at h1
  linarith

theorem tail_gauss {v : ℝ≥0} (hv : v ≠ 0) (s : ℝ) (hs : 0 ≤ s) :
    gaussianReal 0 v {x | s ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-(s ^ 2) / (2 * v))) := by
  rw [gaussianReal_apply_eq_integral 0 hv]
  apply ENNReal.ofReal_le_ofReal
  set φ := gaussianPDFReal 0 v with hφ
  have hvpos : (0:ℝ) < v := by positivity
  set E := Real.exp (-(s ^ 2) / (2 * v)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hφint : Integrable φ := integrable_gaussianPDFReal 0 v
  have hφnn : ∀ x, 0 ≤ φ x := gaussianPDFReal_nonneg 0 v
  let F : ℝ → ℝ := (Ici (0:ℝ)).indicator φ
  let G : ℝ → ℝ := (Ici s).indicator φ
  have hFint : Integrable F := hφint.indicator measurableSet_Ici
  have hGint : Integrable G := hφint.indicator measurableSet_Ici
  have hFnn : ∀ x, 0 ≤ F x := fun x => Set.indicator_nonneg (fun y _ => hφnn y) x
  have hFint1 : ∫ x, F x = 1 / 2 := by
    simp only [F, integral_indicator measurableSet_Ici]
    rw [integral_Ici_eq_integral_Ioi]; exact half_gauss hv
  have hS : ∫ x in {x : ℝ | s ≤ |x|}, φ x = ∫ x, G |x| := by
    rw [← integral_indicator (measurableSet_le measurable_const measurable_abs)]
    congr 1; ext x
    by_cases hx : s ≤ |x|
    · have : φ |x| = φ x := by simp [hφ, gaussianPDFReal, sq_abs]
      simp [G, Set.indicator, hx, this]
    · simp [G, Set.indicator, hx]
  have hpt : ∀ x, G x ≤ E * F (x - s) := by
    intro x
    by_cases hx : s ≤ x
    · have hx0 : 0 ≤ x - s := by linarith
      simp only [G, F, Set.indicator, Set.mem_Ici, hx, hx0, if_true]
      simp only [hφ, gaussianPDFReal, sub_zero]
      have : Real.exp (-x ^ 2 / (2 * v)) ≤ E * Real.exp (-(x - s) ^ 2 / (2 * v)) := by
        rw [hE, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))
          ≤ (√(2 * Real.pi * v))⁻¹ * (E * Real.exp (-(x - s) ^ 2 / (2 * v))) := by
            apply mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · simp only [G, Set.indicator, Set.mem_Ici, hx, if_false]
      exact mul_nonneg hEpos.le (hFnn _)
  have hshift : Integrable (fun x => E * F (x - s)) := (hFint.comp_sub_right s).const_mul E
  rw [hS, integral_comp_abs (f := G)]
  calc 2 * ∫ x in Ioi (0:ℝ), G x ≤ 2 * ∫ x, E * F (x - s) := by
        gcongr
        refine le_trans (setIntegral_le_integral hGint (ae_of_all _ fun x => ?_)) ?_
        · exact Set.indicator_nonneg (fun y _ => hφnn y) x
        · exact integral_mono hGint hshift hpt
    _ = E := by
        rw [integral_const_mul, integral_sub_right_eq_self F s, hFint1]; ring

open OMA.S_arxiv_1905_08515 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hZm hZ
  have hbound : ∀ i, P {ω | c * t ≤ |Z i ω|} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro i
    have hS : MeasurableSet {x : ℝ | c * t ≤ |x|} := measurableSet_le measurable_const measurable_abs
    have : P {ω | c * t ≤ |Z i ω|} = (P.map (Z i)) {x : ℝ | c * t ≤ |x|} := by
      rw [Measure.map_apply (hZm i) hS]; rfl
    rw [this, hZ i]
    by_cases h0 : ‖u i‖₊ = 0
    · have hu0 : (‖u i‖₊ ^ 2 : ℝ≥0) = 0 := by rw [h0]; simp
      rw [hu0, gaussianReal_zero_var, Measure.dirac_apply' _ hS]
      by_cases hm : (0:ℝ) ∈ {x : ℝ | c * t ≤ |x|}
      · have : c * t ≤ 0 := by simpa using hm
        have : t = 0 := by nlinarith
        simp [this, hm]
      · simp [hm]
    · have hvne : (‖u i‖₊ ^ 2 : ℝ≥0) ≠ 0 := pow_ne_zero _ h0
      refine (tail_gauss hvne (c * t) (by positivity)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hv : ((‖u i‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖u i‖ ^ 2 := by simp
      rw [hv]
      have hpos : 0 < ‖u i‖ := by
        rcases (norm_nonneg (u i)).lt_or_eq with h | h
        · exact h
        · exfalso; apply h0; ext; simp [← h]
      have hle : ‖u i‖ ^ 2 ≤ c ^ 2 := by
        have := hu i
        nlinarith
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg t, mul_pos hpos hpos]
  calc P {ω | ∃ i, c * t ≤ |Z i ω|}
      = P (⋃ i, {ω | c * t ≤ |Z i ω|}) := by congr 1; ext ω; simp
    _ ≤ ∑ i, P {ω | c * t ≤ |Z i ω|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : ι, ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by simp
