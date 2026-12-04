import OMAStatements.S_mo_321864
import Mathlib

open OMA.S_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
