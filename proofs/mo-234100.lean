import OMAStatements.S_mo_234100
import Mathlib

open OMA.S_mo_234100 in
theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  haveI : Fact (1 < p) := ⟨hp⟩
  refine ⟨?_, ZMod.natCast_self p, one_ne_zero⟩
  rintro B hB ⟨a, ha1, haB, ha0⟩
  have := (ZMod.natCast_eq_zero_iff a p).mp ha0
  have := Nat.le_of_dvd (by omega) this
  omega
