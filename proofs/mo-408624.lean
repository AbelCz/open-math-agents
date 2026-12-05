import OMAStatements.S_mo_408624
import Mathlib

open MeasureTheory OMA.S_mo_408624
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar μ
  have hg : Measurable fun x => ENNReal.ofReal (Real.exp (carrier x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hcar)
  refine ⟨fun S hS => ?_, ?_⟩
  · simp only [μ]
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · have htilt : Measurable (tilt theta psi) := by
      unfold tilt
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      exact (Finset.measurable_sum _ fun i _ => (measurable_const.mul (measurable_pi_apply i))).sub_const _
    have hf : Measurable fun x => ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi)) := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      refine ((Finset.measurable_sum _ fun i _ => (measurable_const.mul ((measurable_pi_apply i).comp hstat))).add hcar).sub_const _
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS]
    simp only [μ]
    have key := setLIntegral_withDensity_eq_lintegral_mul₀ (μ := dx)
      (f := fun x => ENNReal.ofReal (Real.exp (carrier x))) hg.aemeasurable
      (g := fun x => tilt theta psi (stat x)) (htilt.comp hstat).aemeasurable (hstat hS)
    rw [setLIntegral_map hS htilt hstat, key]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, Function.comp_apply, tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
