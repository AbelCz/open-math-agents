import OMAStatements.S_mo_231561
import Mathlib

universe u

theorem OMA.aux (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    ((∃ u : K, u^2 = -3) ↔ ∃ v : K, v^2+v+1 = 0) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    field_simp
    linear_combination hu
  · rintro ⟨v, hv⟩
    exact ⟨2 * v + 1, by linear_combination 4 * hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  exact OMA.aux K h2
