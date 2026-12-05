import OMAStatements.S_mo_219550
import Mathlib

open OMA.S_mo_219550 in
theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d hd h5 h7
  obtain ⟨k, hk⟩ := hd
  have a1 : 3 ∣ 5 + d → False := fun h => by
    have := (Nat.Prime.eq_one_or_self_of_dvd h5 3 h)
    omega
  have a2 : 3 ∣ 7 + d → False := fun h => by
    have := (Nat.Prime.eq_one_or_self_of_dvd h7 3 h)
    omega
  have h3 : d % 3 = 0 := by
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h
    · exact h
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) a1
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) a2
  omega
