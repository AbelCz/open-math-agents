import OMAStatements.S_mo_284505
import Mathlib

open MeasureTheory Set

open OMA.S_mo_284505 in
theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp
  · rw [Measure.dirac_apply' _ measurableSet_Ioo]
    simp
  · rw [integral_dirac' _ _ (measurable_const.indicator measurableSet_Icc).stronglyMeasurable]
    simp
  · rw [integral_dirac' _ _ (measurable_const.indicator measurableSet_Ioo).stronglyMeasurable]
    simp
