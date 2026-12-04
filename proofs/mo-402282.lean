import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have hF : FermatLastTheoremWith ℚ 4 :=
    ((fermatLastTheoremWith_nat_int_rat_tfae 4).out 0 2).mp fermatLastTheoremFour
  have hroot : ∀ z : ℚ, z ^ (4 * k) = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    have h1 : |z| ^ (4 * k) = 1 := by rw [← abs_pow, hz, abs_one]
    have h2 : |z| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg z) (by omega)).mp h1
    exact (abs_eq zero_le_one).mp h2
  have heven : ∀ z : ℚ, (z = 1 ∨ z = -1) → z ^ (4 * k) = 1 := by
    rintro z (rfl | rfl)
    · simp
    · exact Even.neg_one_pow ⟨2 * k, by ring⟩
  constructor
  · intro h
    have h' : (x ^ k) ^ 4 + (y ^ k) ^ 4 = 1 ^ 4 := by
      rw [← pow_mul, ← pow_mul, one_pow, mul_comm k 4]
      exact h
    by_cases hx : x = 0
    · left
      refine ⟨hx, hroot y ?_⟩
      rw [hx, zero_pow (by omega), zero_add] at h
      exact h
    · by_cases hy : y = 0
      · right
        refine ⟨hy, hroot x ?_⟩
        rw [hy, zero_pow (by omega), add_zero] at h
        exact h
      · exact absurd h' (hF (x ^ k) (y ^ k) 1 (pow_ne_zero k hx) (pow_ne_zero k hy) one_ne_zero)
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · rw [zero_pow (by omega), zero_add]
      exact heven y hy
    · rw [zero_pow (by omega), add_zero]
      exact heven x hx
