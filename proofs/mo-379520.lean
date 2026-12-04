import OMAStatements.S_mo_379520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, ?_⟩
    rw [Finset.one_lt_card]
    refine ⟨b, ?_, d, ?_, hbd⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hab, hbc.symm⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hda.symm, hcd⟩
  · rintro ⟨a, c, hac, hcard⟩
    rw [Finset.one_lt_card] at hcard
    obtain ⟨b, hb, d, hd, hbd⟩ := hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    exact ⟨a, b, c, d, G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1, (G.ne_of_adj hb.2).symm, hbd,
      G.ne_of_adj hd.2, hb.1, hb.2.symm, hd.2, hd.1.symm⟩
