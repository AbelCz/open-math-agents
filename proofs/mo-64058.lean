import OMAStatements.S_mo_64058

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  intro K V I _ _ _ _ B S k h
  have : ∀ i, ∃ T : Finset V, S i ⊆ T ∧ T ⊆ B i ∧ T.card = k i := fun i =>
    Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  choose T hT using this
  refine ⟨T, hT, Submodule.span_mono ?_⟩
  exact Set.iUnion_mono fun i => by exact_mod_cast (hT i).1
