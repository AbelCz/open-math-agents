import OMAStatements.S_arxiv_2109_09215

-- Problem: Towards characterizing the $>ω^2$-fickle recursively enumerable Turing degrees
-- Upstream: formal-conjectures statements/arxiv-2109.09215.lean:0 (declaration OMA.S_arxiv_2109_09215.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  intro L _ _ h
  obtain ⟨a, b, c, habc⟩ := h
  by_contra hcon
  have hall : ∀ p : L, SupIrred p → SupPrime p := by
    intro p hp
    by_contra hnp
    exact hcon ⟨p, hp, hnp⟩
  apply habc
  haveI : Nonempty L := ⟨a⟩
  letI := Fintype.ofFinite L
  letI : OrderBot L := Fintype.toOrderBot L
  apply le_antisymm
  · obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition (a ⊓ (b ⊔ c))
    rw [← hs]
    apply Finset.sup_le
    intro p hp
    have hple : p ≤ a ⊓ (b ⊔ c) := by
      rw [← hs]
      exact Finset.le_sup (f := id) hp
    have hpa : p ≤ a := hple.trans inf_le_left
    have hpbc : p ≤ b ⊔ c := hple.trans inf_le_right
    rcases (hall p (hirr hp)).2 hpbc with h1 | h1
    · exact (le_inf hpa h1).trans le_sup_left
    · exact (le_inf hpa h1).trans le_sup_right
  · exact le_inf_sup
