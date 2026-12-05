import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha hn hdiv
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2a : ¬ (p : ℤ) ∣ 2 * a := fun h => hn (by
    have : 6 * a = 3 * (2 * a) := by ring
    rw [this]; exact dvd_mul_of_dvd_right h 3)
  have h2 : ¬ (p : ℤ) ∣ 2 := fun h => hn (by
    have : 6 * a = 2 * (3 * a) := by ring
    rw [this]; exact dvd_mul_of_dvd_left h _)
  have hcop : IsCoprime (2 * a) (p : ℤ) :=
    ((Irreducible.coprime_iff_not_dvd hpp.irreducible).mpr h2a).symm
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hdiv
  have cancel : ∀ x : ℤ, (p : ℤ) ∣ 4 * a * x → (p : ℤ) ∣ x := by
    intro x hx
    rcases hpp.dvd_or_dvd hx with h | h
    · exfalso
      have : 4 * a = 2 * (2 * a) := by ring
      rw [this] at h
      rcases hpp.dvd_or_dvd h with h' | h'
      · exact h2 h'
      · exact h2a h'
    · exact h
  refine ⟨-(a * r + b) * u, cancel _ ?_, cancel _ ?_⟩
  · refine ⟨((a * r + b) * v) ^ 2 * p - 2 * ((a * r + b) * v) * a * r + k, ?_⟩
    have e : 2 * a * (-(a * r + b) * u) + b = (a * r + b) * v * p - a * r := by
      linear_combination (-(a * r + b)) * huv
    have : 4 * a * (a * (-(a * r + b) * u) ^ 2 + b * (-(a * r + b) * u) + c) =
        (2 * a * (-(a * r + b) * u) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
    rw [this, e]
    linear_combination hk
  · refine ⟨((a * r + b) * v) ^ 2 * p + 2 * ((a * r + b) * v) * a * r + k, ?_⟩
    have e : 2 * a * (-(a * r + b) * u + r) + b = (a * r + b) * v * p + a * r := by
      linear_combination (-(a * r + b)) * huv
    have : 4 * a * (a * (-(a * r + b) * u + r) ^ 2 + b * (-(a * r + b) * u + r) + c) =
        (2 * a * (-(a * r + b) * u + r) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
    rw [this, e]
    linear_combination hk
