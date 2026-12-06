import OMAStatements.S_arxiv_1804_07146

-- Problem: On the distribution of random words in a compact Lie group
-- Upstream: formal-conjectures statements/arxiv-1804.07146.lean:0 (declaration OMA.S_arxiv_1804_07146.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  classical
  intro G _ k ℓ g
  unfold OMA.S_arxiv_1804_07146.wordProducts
  set f : Fin k ⊕ Fin k → G := Sum.elim g (fun j => (g j)⁻¹) with hf
  let Φ : Sym (Fin k ⊕ Fin k) ℓ → G := fun s => (s.1.map f).prod
  have hsub : (Finset.univ.image fun w : Fin ℓ → Fin k ⊕ Fin k => ∏ i, f (w i)) ⊆
      Finset.univ.image Φ := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨⟨Multiset.map w Finset.univ.val, by simp⟩, Finset.mem_univ _, ?_⟩
    simp only [Φ, Multiset.map_map]
    rfl
  calc _ ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).card := Finset.card_image_le
    _ = (2 * k + ℓ - 1).choose ℓ := by
      rw [Finset.card_univ, Sym.card_sym_eq_choose]
      simp [two_mul]
