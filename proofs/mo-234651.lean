import OMAStatements.S_mo_234651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hD
  have h1 : (k*p)*(k*s)-(k*q)*(k*r) = k^2 * (p*s-q*r) := by ring
  have h2 : OMA.S_mo_234651.quartic a b c d e (x*(k*p)+y*(k*r)) (x*(k*q)+y*(k*s))
      = k^4 * OMA.S_mo_234651.quartic a b c d e (x*p+y*r) (x*q+y*s) := by
    unfold OMA.S_mo_234651.quartic; ring
  rw [h1, h2]
  field_simp
