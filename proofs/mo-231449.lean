import OMAStatements.S_mo_231449
import Mathlib

-- Problem: Generalization of the sign representation to Hopf algebras
-- Upstream: formal-conjectures statements/mo-231449.lean:0 (declaration OMA.S_mo_231449.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Sol231449

open Equiv

theorem sign_swap (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    Perm.sign (Equiv.mulLeft (swap a b)) = (-1) ^ (n.factorial / 2) := by
  have h2 : (Equiv.mulLeft (swap a b)) ^ 2 = 1 := by
    ext x : 1
    simp [pow_two, ← mul_assoc]
  rw [Perm.sign_of_pow_two_eq_one h2]
  have hfix : Fintype.card (Function.fixedPoints (Equiv.mulLeft (swap a b))) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    have hx : swap a b * x.1 = x.1 := x.2
    have h1 : swap a b = 1 := by simpa using hx
    exact hab (swap_eq_one_iff.mp h1)
  rw [hfix, Fintype.card_perm, Fintype.card_fin, Nat.sub_zero]

theorem sign_all (n : ℕ) (hn : 4 ≤ n) (g : Perm (Fin n)) :
    Perm.sign (Equiv.mulLeft g) = 1 := by
  induction g using Perm.swap_induction_on with
  | one =>
    have : Equiv.mulLeft (1 : Perm (Fin n)) = 1 := by
      ext x : 1
      simp
    rw [this, map_one]
  | swap_mul f x y hxy ih =>
    rw [Equiv.mulLeft_mul, map_mul, ih, mul_one, sign_swap n x y hxy]
    have h24 : (24 : ℕ) ∣ n.factorial := Nat.factorial_dvd_factorial hn
    obtain ⟨k, hk⟩ := h24
    have : n.factorial / 2 = 2 * (6 * k) := by omega
    rw [this, pow_mul]
    simp

end OMA.Sol231449

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨OMA.Sol231449.sign_all, ?_, ?_⟩
  · rw [OMA.Sol231449.sign_swap 2 0 1 (by decide)]
    rfl
  · rw [OMA.Sol231449.sign_swap 3 0 1 (by decide)]
    rfl
