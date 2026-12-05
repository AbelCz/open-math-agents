import OMAStatements.S_mo_261406

open OMA.S_mo_261406

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    have := congrFun h 2
    simpa [root] using this
  · intro k; simp [pair, root]
  · intro k x y
    simp only [pair, reflect, root]
    simp
    ring
  · intro k x
    funext i
    simp only [pair, reflect, root]
    simp
    ring
