import OMAStatements.S_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have : f g ∈ L := by
      have := (QuotientGroup.eq_one_iff _).mp (show QuotientGroup.map K L f h.le (g : G ⧸ K) = 1 from hq)
      exact this
    have hg : g ∈ K := by rw [h]; exact this
    simp [(QuotientGroup.eq_one_iff g).mpr hg]
  · intro y
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g, hg⟩ := hs (x : H ⧸ L) |> fun h => h
    refine ⟨(g : G ⧸ K), ?_⟩
    simp only [QuotientGroup.map_mk]
    rw [← hx]
    exact hg
