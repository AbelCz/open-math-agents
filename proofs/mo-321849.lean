import OMAStatements.S_mo_321849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  intro I x
  constructor
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have hd := Polynomial.natDegree_le_of_dvd h (Polynomial.X_ne_zero (R := ℂ))
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hd
    omega
  · show (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
