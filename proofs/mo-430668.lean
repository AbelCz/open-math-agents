import OMAStatements.S_mo_430668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  have hc : c = a * (b / a) ^ 2 := by
    field_simp
    linear_combination h1
  refine ⟨hc, ?_⟩
  field_simp
  linear_combination a * h2 + b * h1
