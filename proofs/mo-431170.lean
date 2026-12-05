import OMAStatements.S_mo_431170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : ((Nat.gcd a b : ℕ) : ℤ) ∣ (c : ℤ) := by
      rw [← h]
      exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) _)
    exact Int.natCast_dvd_natCast.mp h1
  · rintro ⟨m, hm⟩
    refine ⟨Nat.gcdA a b * m, Nat.gcdB a b * m, ?_⟩
    have := Nat.gcd_eq_gcd_ab a b
    rw [hm]
    push_cast
    linear_combination (m : ℤ) * this.symm
