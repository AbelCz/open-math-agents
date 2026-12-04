import OMAStatements.S_arxiv_1801_04636

open Set Filter OMA.S_arxiv_1801_04636 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  obtain ⟨b, hb⟩ := (hK.image hf).bddBelow
  constructor
  · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => f (orbit (n : ℤ) x)) :=
      isBoundedUnder_of ⟨b, fun n => hb ⟨_, hinv x hxK n, rfl⟩⟩
    exact limsup_le_of_le hbdd.isCoboundedUnder_le (Eventually.of_forall fun n => hx n)
  · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    exact ⟨⟨x, hxK, rfl⟩, ciSup_le fun n => hx n⟩
