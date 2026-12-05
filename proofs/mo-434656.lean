import OMAStatements.S_mo_434656
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have m1 : (X ^ n + C s : ℂ[X]).Monic := by
    apply Polynomial.monic_X_pow_add_C _ hn.ne'
  have m2 : (X ^ n - C s : ℂ[X]).Monic := by
    apply Polynomial.monic_X_pow_sub_C _ hn.ne'
  have m3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic := by
    apply Polynomial.monic_X_pow_sub_C _ (by omega)
  have d1 : (X ^ n + C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m1, sub_modByMonic, h1, sub_self]
  have d2 : (X ^ n - C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd m2, sub_modByMonic, h2, sub_self]
  have hcop : IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
    refine ⟨C (1 / (2 * s)), -C (1 / (2 * s)), ?_⟩
    have : (C (1 / (2 * s)) : ℂ[X]) * C (2 * s) = 1 := by
      rw [← C_mul]; rw [show 1 / (2 * s) * (2 * s) = 1 by field_simp]; simp
    have h2c : (C (2 * s) : ℂ[X]) = C s + C s := by rw [two_mul, C_add]
    calc _ = C (1 / (2 * s)) * (C s + C s) := by ring
      _ = C (1 / (2 * s)) * C (2 * s) := by rw [h2c]
      _ = 1 := this
  have hprod : (X ^ n + C s : ℂ[X]) * (X ^ n - C s) = X ^ (2 * n) - C (s ^ 2) := by
    rw [map_pow]; ring
  have d3 : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]) ∣ P - Q := by
    rw [← hprod]; exact hcop.mul_dvd d1 d2
  have := (modByMonic_eq_zero_iff_dvd m3).2 d3
  rw [sub_modByMonic, sub_eq_zero] at this
  exact this
