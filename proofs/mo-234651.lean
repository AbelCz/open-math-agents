import OMAStatements.S_mo_234651

open OMA.S_mo_234651

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hd
  have h2 : ((k*p)*(k*s)-(k*q)*(k*r)) = k^2 * (p*s-q*r) := by ring
  have h3 : quartic a b c d e (x*(k*p)+y*(k*r)) (x*(k*q)+y*(k*s)) =
      k^4 * quartic a b c d e (x*p+y*r) (x*q+y*s) := by
    unfold quartic; ring
  rw [h2, h3]
  have : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  field_simp
