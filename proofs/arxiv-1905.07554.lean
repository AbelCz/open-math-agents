import OMAStatements.S_arxiv_1905_07554

-- Problem: The Lie algebra of classical mechanics
-- Upstream: formal-conjectures statements/arxiv-1905.07554.lean:0 (declaration OMA.S_arxiv_1905_07554.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ h1 h2 n xs hlen hxs y hy
  have key : ∀ (xs : List L), (∀ x ∈ xs, x ∈ G 0) → ∀ (m : ℕ) (z : L), z ∈ G m →
      xs.foldr (fun x z => ⁅x, z⁆) z ∈ G (m - xs.length) := by
    intro xs
    induction xs with
    | nil => intro _ m z hz; simpa using hz
    | cons x t ih =>
      intro hx m z hz
      have hx0 : x ∈ G 0 := hx x (by simp)
      have ht := ih (fun a ha => hx a (by simp [ha])) m z hz
      simp only [List.foldr_cons, List.length_cons]
      generalize t.foldr (fun x z => ⁅x, z⁆) z = w at ht
      by_cases hk : m - t.length = 0
      · rw [h2 x hx0 w (by rw [hk] at ht; exact ht)]
        exact (G _).zero_mem
      · have := h1 0 (m - t.length) (Or.inr (by omega)) x hx0 w ht
        have e : 0 + (m - t.length) - 1 = m - (t.length + 1) := by omega
        rw [e] at this
        exact this
  cases xs with
  | nil => simp at hlen
  | cons x t =>
    have hx0 : x ∈ G 0 := hxs x (by simp)
    have ht := key t (fun a ha => hxs a (by simp [ha])) n y hy
    simp only [List.length_cons] at hlen
    have : t.length = n := by omega
    rw [this, Nat.sub_self] at ht
    simp only [List.foldr_cons]
    exact h2 x hx0 _ ht
