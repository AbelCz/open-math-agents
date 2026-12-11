import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1

-- Step VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R1
-- Credit: @AbelCz
-- H1 := (∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α),     ∃ G' : SimpleGraph α,       G ≤ G' ∧ G'.dominationNumber = G.dominationNumber ∧       ∀ G'' : SimpleGraph α, G' < G'' → G''.dominationNumber < G'.dominationNumber) ∧   (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]     (G G' : SimpleGraph α) (H H' : SimpleGraph β),     G ≤ G' → H ≤ H' → (G' □ H').dominationNumber ≤ (G □ H).dominationNumber)

open SimpleGraph

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R1.H1
  have mono : ∀ {α : Type} [Fintype α] [DecidableEq α] (G G' : SimpleGraph α), G ≤ G' →
      G'.dominationNumber ≤ G.dominationNumber := by
    intro α _ _ G G' h
    have hne : {n | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
      ⟨Finset.univ.card, Finset.univ, ⟨fun v => Or.inl (by simp), rfl⟩⟩
    obtain ⟨D, hD⟩ := Nat.sInf_mem hne
    unfold dominationNumber
    apply Nat.sInf_le
    refine ⟨D, ⟨fun v => ?_, hD.card_eq⟩⟩
    rcases hD.isDominating v with h1 | ⟨w, hw, hadj⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, h hadj⟩
  refine ⟨?_, ?_⟩
  · intro α _ _ G
    classical
    have hfin : ({G' : SimpleGraph α | G ≤ G' ∧ G'.dominationNumber = G.dominationNumber}).Finite :=
      Set.toFinite _
    obtain ⟨M, ⟨hGM, hMeq⟩, hmax⟩ := hfin.exists_maximal ⟨G, le_rfl, rfl⟩
    refine ⟨M, hGM, hMeq, fun G'' hlt => ?_⟩
    rcases (mono M G'' hlt.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have : G'' ≤ M := hmax ⟨hGM.trans hlt.le, h.trans hMeq⟩ hlt.le
      exact absurd hlt (not_lt_of_ge this)
  · intro α β _ _ _ _ G G' H H' hG hH
    apply mono
    intro x y hxy
    rw [boxProd_adj] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hG h1, h2⟩
    · exact Or.inr ⟨hH h1, h2⟩
