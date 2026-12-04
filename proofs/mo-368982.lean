import OMAStatements.S_mo_368982

open MvPolynomial Finsupp

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  rw [MvPolynomial.ext_iff]
  simp only [coeff_add, coeff_pderiv, coeff_zero]
