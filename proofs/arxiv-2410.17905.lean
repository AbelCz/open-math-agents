import OMAStatements.S_arxiv_2410_17905

-- Problem: Key subgroups in the Polish group of all automorphisms of the rational circle
-- Upstream: formal-conjectures statements/arxiv-2410.17905.lean:0 (declaration OMA.S_arxiv_2410_17905.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2410_17905 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := by
  refine ⟨?_, ?_⟩
  · intro X _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c h
      unfold circOfLt at *
      tauto
    · intro a b c
      unfold circOfLt
      grind
    · intro a b c d
      unfold circOfLt
      grind
    · intro a b c
      unfold circOfLt
      grind
  · intro X R ⟨hC, hA, hT, hTot⟩ z
    have L0 : ∀ a b, ¬ R a a b := fun a b h => hA a a b h h
    have L0' : ∀ a b, ¬ R a b a := fun a b h => L0 a b (hC _ _ _ (hC _ _ _ h))
    have L0'' : ∀ a b, ¬ R b a a := fun a b h => L0 a b (hC _ _ _ h)
    have L1 : ∀ a b c d, R a b c → R a c d → R b c d := fun a b c d h1 h2 =>
      hC _ _ _ (hC _ _ _ (hT c d a b (hC _ _ _ h2) (hC _ _ _ (hC _ _ _ h1))))
    have hfw : ∀ x y w, cutLt R z x y → cutLt R z y w → R x y w := by
      intro x y w h1 h2
      unfold cutLt at h1 h2
      rcases h1 with ⟨rfl, hy⟩ | ⟨hx, hy, h1⟩
      · rcases h2 with ⟨h, _⟩ | ⟨_, _, h2⟩
        · exact absurd h hy
        · exact h2
      · rcases h2 with ⟨h, _⟩ | ⟨_, _, h2⟩
        · exact absurd h hy
        · exact L1 z x y w h1 h2
    have htr : ∀ a b c, cutLt R z a b → cutLt R z b c → cutLt R z a c := by
      intro a b c h1 h2
      unfold cutLt at *
      rcases h1 with ⟨rfl, hy⟩ | ⟨hx, hy, h1⟩
      · rcases h2 with ⟨h, _⟩ | ⟨_, hc, h2⟩
        · exact absurd h hy
        · exact Or.inl ⟨rfl, hc⟩
      · rcases h2 with ⟨h, _⟩ | ⟨_, hc, h2⟩
        · exact absurd h hy
        · exact Or.inr ⟨hx, hc, hT _ _ _ _ h1 h2⟩
    have hirr : ∀ a, ¬ cutLt R z a a := by
      intro a h
      unfold cutLt at h
      rcases h with ⟨h1, h2⟩ | ⟨_, _, h⟩
      · exact h2 h1
      · exact L0'' _ _ h
    have htot : ∀ a b, cutLt R z a b ∨ a = b ∨ cutLt R z b a := by
      intro a b
      unfold cutLt
      by_cases hab : a = b
      · exact Or.inr (Or.inl hab)
      by_cases ha : a = z
      · subst ha; exact Or.inl (Or.inl ⟨rfl, fun h => hab h.symm⟩)
      by_cases hb : b = z
      · subst hb; exact Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩))
      rcases hTot z a b (fun h => ha h.symm) hab (fun h => hb h.symm) with h | h
      · exact Or.inl (Or.inr ⟨ha, hb, h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hb, ha, h⟩))
    have h5 : ∀ x y w, circOfLt (cutLt R z) x y w ↔ R x y w := by
      intro x y w
      constructor
      · intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hfw _ _ _ h1 h2
        · exact hC _ _ _ (hC _ _ _ (hfw _ _ _ h1 h2))
        · exact hC _ _ _ (hfw _ _ _ h1 h2)
      · intro h
        have hxy : x ≠ y := by rintro rfl; exact L0 _ _ h
        have hyw : y ≠ w := by rintro rfl; exact L0'' _ _ h
        have hxw : x ≠ w := by rintro rfl; exact L0' _ _ h
        have n1 : ¬ R x w y := fun h' => hA _ _ _ (hC _ _ _ h) (hC _ _ _ h')
        have n2 : ¬ R y x w := hA _ _ _ h
        have n3 : ¬ R w y x := fun h' => hA _ _ _ (hC _ _ _ h) h'
        unfold circOfLt
        rcases htot x y with a1 | a1 | a1
        · rcases htot y w with a2 | a2 | a2
          · exact Or.inl ⟨a1, a2⟩
          · exact absurd a2 hyw
          · rcases htot x w with a3 | a3 | a3
            · exact absurd (hfw _ _ _ a3 a2) n1
            · exact absurd a3 hxw
            · exact Or.inr (Or.inr ⟨a3, a1⟩)
        · exact absurd a1 hxy
        · rcases htot y w with a2 | a2 | a2
          · rcases htot x w with a3 | a3 | a3
            · exact absurd (hfw _ _ _ a1 a3) n2
            · exact absurd a3 hxw
            · exact Or.inr (Or.inl ⟨a2, a3⟩)
          · exact absurd a2 hyw
          · exact absurd (hfw _ _ _ a2 a1) n3
    refine ⟨⟨hirr, htr, htot⟩, ?_, h5, ?_⟩
    · intro x hx
      exact Or.inl ⟨rfl, hx⟩
    · intro c d hd hn x
      constructor
      · rintro ⟨h1, h2⟩
        exact hfw _ _ _ h1 h2
      · intro h
        have hcd : c ≠ d := by rintro rfl; exact L0' _ _ h
        have hlt : cutLt R z c d := by
          by_cases hc : c = z
          · exact Or.inl ⟨hc, hd⟩
          · rcases hTot c z d hc (fun h => hd h.symm) hcd with h' | h'
            · exact absurd h' hn
            · exact Or.inr ⟨hc, hd, hC _ _ _ (hC _ _ _ h')⟩
        rcases (h5 c x d).mpr h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd (htr _ _ _ hlt h2) (hirr _)
        · exact absurd (htr _ _ _ hlt h1) (hirr _)
