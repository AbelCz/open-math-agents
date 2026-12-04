import OMAStatements.S_mo_434656

-- Problem: Is this FFT algorithm known?
-- Upstream: formal-conjectures statements/mo-434656.lean:0 (declaration OMA.S_mo_434656.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- X^n + s and X^n - s are coprime monic polynomials whose product is X^(2n) - s^2.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hn0 : n ≠ 0 := hn.ne'
  have m1 : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn0
  have m2 : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn0
  have m3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have d1 : (X ^ n + C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m1, sub_modByMonic, h1, sub_self]
  have d2 : (X ^ n - C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m2, sub_modByMonic, h2, sub_self]
  have hc : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), - C (1 / (2 * s)), ?_⟩
    have : (C (1 / (2 * s)) * (X ^ n + C s) + -C (1 / (2 * s)) * (X ^ n - C s) : ℂ[X])
        = C (1 / (2 * s) * (2 * s)) := by
      rw [C_mul, C_mul]; simp only [map_ofNat]; ring
    rw [this, one_div, inv_mul_cancel₀ (by simpa using hs), C_1]
  have d3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) ∣ P - Q := by
    have e : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) = (X ^ n + C s) * (X ^ n - C s) := by
      rw [C_pow]; ring
    rw [e]; exact hc.mul_dvd d1 d2
  have := (modByMonic_eq_zero_iff_dvd m3).mpr d3
  rw [sub_modByMonic, sub_eq_zero] at this
  exact this
