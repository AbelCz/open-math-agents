import OMAStatements.S_mo_357764
import Mathlib

open Set OMA.S_mo_357764 in
theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  simp only [mem_setOf_eq, mem_iUnion]
  constructor
  · intro h
    obtain ⟨s, ⟨α, rfl, hα⟩, hrs⟩ := lt_sSup_iff.1 h
    obtain ⟨a, b, ha, hab, hb, hx, C, hC⟩ := hα
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hrs, hC⟩, hx⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hrα, hC⟩, hx⟩
    exact lt_of_lt_of_le hrα (le_sSup ⟨α, rfl, a, b, ha, hab, hb, hx, C, hC⟩)
