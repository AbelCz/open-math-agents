import OMAStatements.S_mo_283201
import Mathlib

open OMA.S_mo_283201

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hdisc hL hg
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro h
    apply hdisc
    have : (p : ℤ) ∣ m ^ 2 := dvd_pow h (by norm_num)
    exact dvd_sub this ⟨4 * n, by ring⟩
  -- coefficient identities
  have a1 := hg 1 0
  have a2 := hg 0 1
  have a3 := hg 1 1
  have e1 : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by linarith
  have e2 : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by linarith
  have e3 : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
    linarith
  set D : ℤ := u₁ * v₂ - u₂ * v₁ with hD
  have hdisc2 : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = D ^ 2 * (m ^ 2 - 4 * p * n) := by
    have : ((p : ℤ) * s₁) ^ 2 - 4 * (p * s₂) * (p * s₀) = D ^ 2 * (m ^ 2 - 4 * p * n) := by
      rw [e1, e2, e3, hD]; ring
    rw [← this]; ring
  -- p divides D
  have hu1 : (p : ℤ) ∣ m * u₁ + n * v₁ := (hL u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have hu2 : (p : ℤ) ∣ m * u₂ + n * v₂ := (hL u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  have hpD : (p : ℤ) ∣ D := by
    have : (p : ℤ) ∣ m * D := by
      have : m * D = v₂ * (m * u₁ + n * v₁) - v₁ * (m * u₂ + n * v₂) := by rw [hD]; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hu1 _) (dvd_mul_of_dvd_right hu2 _)
    rcases hpZ.dvd_or_dvd this with h | h
    · exact absurd h hpm
    · exact h
  -- the matrix N
  obtain ⟨a, b, ha1, ha2⟩ := (hL p 0).mp ⟨n * 0 + m, by ring⟩
  obtain ⟨a', b', hb1, hb2⟩ := (hL 0 p).mp ⟨n, by ring⟩
  have hdet : D * (a * b' - a' * b) = (p : ℤ) ^ 2 := by
    rw [hD]
    linear_combination (v₁ * a' + v₂ * b') * ha1.symm + (-(u₁ * a' + u₂ * b')) * ha2.symm
      + (p : ℤ) * hb2.symm + 0 * hb1
  obtain ⟨e, he⟩ := hpD
  set δ : ℤ := a * b' - a' * b with hδ
  have heδ : e * δ = p := by
    have : (p : ℤ) * (e * δ) = p * p := by
      rw [← mul_assoc, ← he]; rw [hdet]; ring
    exact mul_left_cancel₀ hp0 this
  have hdv : e ∣ (p : ℤ) := ⟨δ, heδ.symm⟩
  have hnat : e.natAbs ∣ p := by
    have := Int.natAbs_dvd_natAbs.mpr hdv
    simpa using this
  have hD2 : D ^ 2 = (p : ℤ) ^ 2 → False → False := fun _ h => h
  have key : D ^ 2 = (p : ℤ) ^ 2 := by
    rcases hp.eq_one_or_self_of_dvd _ hnat with h1 | h1
    · rcases Int.natAbs_eq_iff.mp h1 with h | h
      · rw [he, h]; ring
      · rw [he, h]; ring
    · exfalso
      have hδ1 : δ = 1 ∨ δ = -1 := by
        rcases Int.natAbs_eq_iff.mp h1 with h | h
        · left
          rw [h] at heδ
          exact mul_left_cancel₀ hp0 (by linarith)
        · right
          rw [h] at heδ
          have : (p : ℤ) * δ = p * (-1) := by linarith
          exact mul_left_cancel₀ hp0 this
      have f1 : u₁ * δ = p * b' := by rw [hδ]; linear_combination b' * ha1.symm - b * hb1.symm
      have f2 : u₂ * δ = -(p * a') := by rw [hδ]; linear_combination (-a') * ha1.symm + a * hb1.symm
      have f3 : v₁ * δ = -(p * b) := by rw [hδ]; linear_combination b' * ha2.symm - b * hb2.symm
      have f4 : v₂ * δ = p * a := by rw [hδ]; linear_combination (-a') * ha2.symm + a * hb2.symm
      have hdivs : (p : ℤ) ∣ u₁ ∧ (p : ℤ) ∣ u₂ ∧ (p : ℤ) ∣ v₁ ∧ (p : ℤ) ∣ v₂ := by
        rcases hδ1 with h | h <;> rw [h] at f1 f2 f3 f4
        · refine ⟨⟨b', by linarith⟩, ⟨-a', by linarith⟩, ⟨-b, by linarith⟩, ⟨a, by linarith⟩⟩
        · refine ⟨⟨-b', by linarith⟩, ⟨a', by linarith⟩, ⟨b, by linarith⟩, ⟨-a, by linarith⟩⟩
      obtain ⟨d1, d2, d3, d4⟩ := hdivs
      obtain ⟨a2, b2, g1, g2⟩ := (hL n (-m)).mp ⟨0, by ring⟩
      have : (p : ℤ) ∣ m := by
        have : (p : ℤ) ∣ -m := by
          rw [g2]; exact dvd_add (dvd_mul_of_dvd_right d3 _) (dvd_mul_of_dvd_right d4 _)
        exact (dvd_neg).mp this
      exact absurd this hpm
  rw [key] at hdisc2
  have hp2 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 hp0
  have : (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀) = (p : ℤ) ^ 2 * (m ^ 2 - 4 * p * n) := hdisc2
  have := mul_left_cancel₀ hp2 this
  linarith
