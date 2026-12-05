import OMAStatements.S_mo_450223
import Mathlib

open OMA.S_mo_450223

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    have : 0 < Fintype.card F := Fintype.card_pos
    omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 hd
  have h3 : x ^ 3 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have h1 : x ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hx; omega
  set w : F := (x : F) with hw
  have hw3 : w ^ 3 = 1 := by
    have := congrArg (fun u : Fˣ => (u : F)) h3
    simpa [hw] using this
  have hw1 : w ≠ 1 := by
    intro h; apply h1; exact Units.ext (by simpa [hw] using h)
  have hsum : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      have : (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
      rw [this, hw3]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hw1
    · exact h
  refine ⟨12 * (2 * w + 1), ?_⟩
  have : (12 * (2 * w + 1)) * (12 * (2 * w + 1)) = 144 * (4 * (w ^ 2 + w + 1) - 3) := by ring
  rw [this, hsum]; ring
