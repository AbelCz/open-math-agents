import OMAStatements.S_mo_403021
import Mathlib

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hb hl
  have hall : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C := ae_all_iff.mpr hb
  filter_upwards [hall, hl] with x hx hlx
  exact le_of_tendsto (hlx.abs) (Filter.Eventually.of_forall hx)
