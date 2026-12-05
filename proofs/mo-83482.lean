import OMAStatements.S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp
    exact ht.ne
  · intro z h0 hp δ hδ
    refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    rw [hp _ (by linarith), h0]
    norm_num [abs_of_pos]
