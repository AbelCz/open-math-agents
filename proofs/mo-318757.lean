import OMAStatements.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hqL hT v hv
  by_contra hcon
  have h1 := hq v
  have h2 := hq (J v)
  have e1 : q v = 0 := by linarith
  have e2 : q (J v) = 0 := by linarith
  exact hv (hT v ((hqL v).mp e1) ((hqL (J v)).mp e2))
