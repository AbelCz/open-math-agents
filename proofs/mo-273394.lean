import OMAStatements.S_mo_273394

-- Problem: when is the average of a function with Gaussian inputs bounded away from zero
-- Upstream: formal-conjectures statements/mo-273394.lean:0 (declaration OMA.S_mo_273394.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hf
  set γ := gaussianReal 0 1 with hγ
  set f : ℝ → ℝ := fun x => x * φ (β * x) with hfdef
  have hneg : γ.map (fun x : ℝ => -x) = γ := by
    rw [hγ, gaussianReal_map_neg]; simp
  have hmeas : AEMeasurable (fun x : ℝ => -x) γ := measurable_neg.aemeasurable
  have hfn : Integrable (fun x => f (-x)) γ := by
    have h' : Integrable f (γ.map (fun x : ℝ => -x)) := by rw [hneg]; exact hf
    exact (integrable_map_measure h'.1 hmeas).1 h'
  have hint : ∫ x, f (-x) ∂γ = ∫ x, f x ∂γ := by
    have := integral_map (μ := γ) hmeas (f := f) (by rw [hneg]; exact hf.1)
    rw [hneg] at this
    exact this.symm
  set h : ℝ → ℝ := fun x => f x + f (-x) with hh
  have hhint : Integrable h γ := hf.add hfn
  have hpos : ∀ x : ℝ, x ≠ 0 → 0 < h x := by
    intro x hx
    simp only [hh, hfdef]
    rcases lt_or_gt_of_ne hx with hx | hx
    · have hy : 0 < -x := by linarith
      have hu : 0 < β * -x := by positivity
      have h1 := hφ (β * -x) hu
      have e : β * x = -(β * -x) := by ring
      rw [e]
      nlinarith [mul_pos hy (sub_pos.2 h1)]
    · have := hφ (β * x) (by positivity)
      have e1 : β * -x = -(β * x) := by ring
      rw [e1]
      nlinarith [mul_pos hx (sub_pos.2 this)]
  have hnn : 0 ≤ᵐ[γ] h := Filter.Eventually.of_forall (fun x => by
    by_cases hx : x = 0
    · simp [hx, hh, hfdef]
    · exact (hpos x hx).le)
  have hae : ∀ᵐ x ∂γ, x ≠ 0 := by
    have hac := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
    have hv : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    exact hac.ae_le hv
  have hsum : 0 < ∫ x, h x ∂γ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hhint]
    by_contra hz
    have hz' : γ (Function.support h) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hz)
    have hae2 : ∀ᵐ x ∂γ, x ∉ Function.support h := measure_eq_zero_iff_ae_notMem.1 hz'
    obtain ⟨x, hx1, hx2⟩ := (hae.and hae2).exists
    exact hx2 (hpos x hx1).ne'
  have hI : ∫ x, h x ∂γ = 2 * ∫ x, f x ∂γ := by
    simp only [hh]
    rw [integral_add hf hfn, hint]; ring
  show 0 < ∫ x, f x ∂γ
  linarith
