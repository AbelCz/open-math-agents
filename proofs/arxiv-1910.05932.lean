import OMAStatements.S_arxiv_1910_05932

-- Problem: Dp-finite fields II: the canonical topology and its relation to henselianity
-- Upstream: formal-conjectures statements/arxiv-1910.05932.lean:0 (declaration OMA.S_arxiv_1910_05932.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_cases h1 : ∃ γ : Γ, γ < 0 ∧ ∀ x ∈ U, x + γ ∈ U
  · exact Or.inl h1
  by_cases h2 : ∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U
  · exact Or.inr (Or.inr (Or.inl h3))
  right; right; right
  have d1 : ∀ γ : Γ, γ + γ ∈ U → γ ∈ U := by
    intro γ h; by_contra hn; exact h2 ⟨γ, hn, h⟩
  have d2 : ∀ γ : Γ, γ ∈ U → γ + γ ∈ U := by
    intro γ h; by_contra hn; exact h3 ⟨γ, hn, h⟩
  have pos : ∀ γ : Γ, 0 < γ → γ ∈ U := by
    intro γ hγ
    by_contra hn
    have key : ∀ x ∈ U, x + (-γ) ∈ U := by
      intro x hx
      by_contra hy
      rcases le_total (x + -γ) γ with hle | hle
      · have e : x ≤ γ + γ := by
          have := add_le_add hle (le_refl γ)
          simpa using this
        exact hn (d1 γ (hU e hx))
      · have e : x ≤ (x + -γ) + (x + -γ) := by
          have := add_le_add (le_refl (x + -γ)) hle
          simpa using this
        exact hy (d1 _ (hU e hx))
    exact h1 ⟨-γ, neg_lt_zero.mpr hγ, key⟩
  have neg : ∀ γ : Γ, γ < 0 → γ ∉ U := by
    intro γ hγ hin
    apply h1
    refine ⟨γ, hγ, ?_⟩
    intro x hx
    rcases le_total x γ with hle | hle
    · exact hU (add_le_add (le_refl x) hle) (d2 x hx)
    · exact hU (add_le_add hle (le_refl γ)) (d2 γ hin)
  by_cases h0 : (0 : Γ) ∈ U
  · right
    ext x
    simp only [Set.mem_Ici]
    constructor
    · intro hx
      by_contra hlt
      exact neg x (not_le.mp hlt) hx
    · intro hx
      rcases hx.eq_or_lt with h | h
      · rw [← h]; exact h0
      · exact pos x h
  · left
    ext x
    simp only [Set.mem_Ioi]
    constructor
    · intro hx
      by_contra hle
      rw [not_lt] at hle
      rcases hle.eq_or_lt with h | h
      · rw [h] at hx; exact h0 hx
      · exact neg x h hx
    · exact pos x
