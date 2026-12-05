import OMAStatements.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdiv]; exact hne
  · calc y + y + y + y = x + x := by rw [hdiv]; abel
      _ = 0 := ht
  · intro hy
    apply hne
    rw [hdiv, hy, add_zero]
