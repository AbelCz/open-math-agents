import OMAStatements.S_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  constructor
  · intro hf x h
    have := hf.dist_le_mul (x + h) x
    simpa [Real.dist_eq] using this
  · intro hf
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hf y (x - y)
    simpa [Real.dist_eq, abs_sub_comm] using this
