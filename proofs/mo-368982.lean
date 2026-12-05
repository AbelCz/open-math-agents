import OMAStatements.S_mo_368982

open MvPolynomial Finsupp

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  constructor
  · intro h m
    have := congrArg (coeff m) h
    simpa [coeff_add, coeff_pderiv] using this
  · intro h
    ext m
    have := h m
    simpa [coeff_add, coeff_pderiv] using this
