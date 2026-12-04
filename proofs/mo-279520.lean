import OMAStatements.S_mo_279520
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  unfold OMA.S_mo_279520.P₁ OMA.S_mo_279520.P₂ OMA.S_mo_279520.P₃ OMA.S_mo_279520.P₄
  have h2 : derivative (2 : ℤ[X]) = 0 := derivative_ofNat 2
  have h11 : derivative (11 : ℤ[X]) = 0 := derivative_ofNat 11
  have h131 : derivative (131 : ℤ[X]) = 0 := derivative_ofNat 131
  have h2666 : derivative (2666 : ℤ[X]) = 0 := derivative_ofNat 2666
  have h6 : derivative (6 : ℤ[X]) = 0 := derivative_ofNat 6
  have h21 : derivative (21 : ℤ[X]) = 0 := derivative_ofNat 21
  have h84 : derivative (84 : ℤ[X]) = 0 := derivative_ofNat 84
  have h92 : derivative (92 : ℤ[X]) = 0 := derivative_ofNat 92
  have h588 : derivative (588 : ℤ[X]) = 0 := derivative_ofNat 588
  have h1908 : derivative (1908 : ℤ[X]) = 0 := derivative_ofNat 1908
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X, h2, h11, h6]
    simp; ring
  · simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X, h2, h11, h6, h21, h84, h131]
    simp; ring
  · simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X, h2, h11, h6, h21, h84, h131, h92, h588, h1908, h2666]
    simp; ring
  · simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X, h2, h11, h6]
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
