import OMAStatements.S_mo_334129

open OMA.S_mo_334129

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have hsec : ∀ γ G, (γ, G) ∈ abstraction R → G = {q | ((γ, q.1), q.2) ∈ R} :=
    fun γ G h => h
  have hG : ∀ γ G, (γ, G) ∈ abstraction R → ∀ a, application G a = application R (γ, a) := by
    intro γ G h a
    rw [hsec γ G h]
    rfl
  refine ⟨?_, fun γ G h => ⟨?_, hG γ G h⟩, ?_⟩
  · intro γ
    refine ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, fun G h => hsec γ G h⟩
  · intro a
    rw [hsec γ G h]
    exact hR (γ, a)
  · refine ⟨abstraction R, ⟨?_, fun γ G h => hG γ G h⟩, ?_⟩
    · intro γ
      exact ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, fun G h => hsec γ G h⟩
    · rintro S ⟨hS, hprop⟩
      ext ⟨γ, G⟩
      have key : ∀ G', (γ, G') ∈ S → G' = {q | ((γ, q.1), q.2) ∈ R} := by
        intro G' hG'
        ext ⟨a, b⟩
        have := hprop γ G' hG' a
        have h2 : b ∈ application G' a ↔ b ∈ application R (γ, a) := by rw [this]
        exact h2
      constructor
      · intro h
        exact (key G h)
      · intro h
        obtain ⟨G', hG', _⟩ := hS γ
        have := key G' hG'
        have hh : G = G' := by rw [this]; exact h
        rw [hh]; exact hG'
