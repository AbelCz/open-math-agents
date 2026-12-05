import OMAStatements.S_mo_219262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ h1 h2
  have e : ∀ k, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp_rw [e]
  have hN : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
  have := geom_sum_mul (ζ ^ d) N
  rw [hN, sub_self] at this
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h2)
