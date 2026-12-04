import OMAStatements.S_mo_83880
import Mathlib

namespace Fab3

theorem lat (a1 a2 b1 b2 c1 c2 : ℤ) :
    (∃ x y : ℤ, x * a1 + y * b1 = c1 ∧ x * a2 + y * b2 = c2) ↔
    (if a1 * b2 - a2 * b1 ≠ 0 then
        (a1 * b2 - a2 * b1 ∣ c1 * b2 - c2 * b1 ∧ a1 * b2 - a2 * b1 ∣ a1 * c2 - a2 * c1)
      else if a1 ≠ 0 ∨ b1 ≠ 0 then
        (a1 * c2 - a2 * c1 = 0 ∧ b1 * c2 - b2 * c1 = 0 ∧ (Int.gcd a1 b1 : ℤ) ∣ c1)
      else if a2 ≠ 0 ∨ b2 ≠ 0 then c1 = 0 ∧ (Int.gcd a2 b2 : ℤ) ∣ c2
      else (c1 = 0 ∧ c2 = 0)) := by
  split_ifs with hD h1 h2
  · constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, ?_, ?_⟩
      · apply mul_left_cancel₀ hD
        linear_combination (-a1) * hx - b1 * hy
      · apply mul_left_cancel₀ hD
        linear_combination (-a2) * hx - b2 * hy
  · have hD0 : a1 * b2 - a2 * b1 = 0 := not_not.mp hD
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      refine ⟨by linear_combination y * hD0, by linear_combination (-x) * hD0, ?_⟩
      exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _)
        (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)
    · rintro ⟨hac, hbc, k, hk⟩
      have hbez := Int.gcd_eq_gcd_ab a1 b1
      have hx1 : (k * Int.gcdA a1 b1) * a1 + (k * Int.gcdB a1 b1) * b1 = c1 := by
        rw [hk, hbez]; ring
      refine ⟨k * Int.gcdA a1 b1, k * Int.gcdB a1 b1, hx1, ?_⟩
      rcases h1 with h | h
      · apply mul_left_cancel₀ h
        linear_combination a2 * hx1 + (k * Int.gcdB a1 b1) * hD0 - hac
      · apply mul_left_cancel₀ h
        linear_combination b2 * hx1 - (k * Int.gcdA a1 b1) * hD0 - hbc
  · have ha1 : a1 = 0 := by by_contra h; exact h1 (Or.inl h)
    have hb1 : b1 = 0 := by by_contra h; exact h1 (Or.inr h)
    subst ha1 hb1
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      refine ⟨by ring, ?_⟩
      exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _)
        (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)
    · rintro ⟨hc1, k, hk⟩
      have hbez := Int.gcd_eq_gcd_ab a2 b2
      refine ⟨k * Int.gcdA a2 b2, k * Int.gcdB a2 b2, by rw [hc1]; ring, ?_⟩
      rw [hk, hbez]; ring
  · have ha1 : a1 = 0 := by by_contra h; exact h1 (Or.inl h)
    have hb1 : b1 = 0 := by by_contra h; exact h1 (Or.inr h)
    have ha2 : a2 = 0 := by by_contra h; exact h2 (Or.inl h)
    have hb2 : b2 = 0 := by by_contra h; exact h2 (Or.inr h)
    subst ha1 hb1 ha2 hb2
    constructor
    · rintro ⟨x, y, rfl, rfl⟩
      exact ⟨by ring, by ring⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, by ring, by ring⟩

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  have h := Fab3.lat a1 a2 b1 b2 c1 c2
  simp only [OMA.S_mo_83880.latticeTest, OMA.S_mo_83880.det, Prod.smul_mk, Prod.mk_add_mk,
    Prod.mk.injEq, smul_eq_mul]
  exact h
