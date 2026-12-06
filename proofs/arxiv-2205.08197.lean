import OMAStatements.S_arxiv_2205_08197

-- Problem: Refined and Generalized $\hat{Z}$ Invariants for Plumbed 3-Manifolds
-- Upstream: formal-conjectures statements/arxiv-2205.08197.lean:0 (declaration OMA.S_arxiv_2205_08197.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2205_08197 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 hξ1 hξ2
  have key : ∀ u v : ℤ, 3 * (10 * v - 5 * e₅ - 2 * e₆) ^ 2 -
      (-390 * u + 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆) ^ 2 =
      390 * OMA.S_arxiv_2205_08197.linking u v e₃ e₄ e₅ e₆ - 364 := by
    intro u v
    unfold OMA.S_arxiv_2205_08197.shift OMA.S_arxiv_2205_08197.linking
    linear_combination (-130) * h3 + 39 * h4 + (-195) * h5 + (-78) * h6
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hch, hlink, hX, hY⟩, -⟩
    simp only at hch hlink hX hY
    dsimp only
    have hv : (X + 5 * e₅ + 2 * e₆) / 10 = v := by omega
    have hnum : 300 * v + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y = 390 * u := by omega
    rw [hv, hnum]
    have hu : 390 * u / 390 = u := by omega
    rw [hu]
    refine ⟨?_, ⟨v, by omega⟩, ⟨u, rfl⟩, hch⟩
    have := key u v
    rw [← hX, ← hY] at this
    linarith
  · intro H
    dsimp only at H
    obtain ⟨hP, ⟨k, hk⟩, ⟨m, hm⟩, hch⟩ := H
    have hv : (X + 5 * e₅ + 2 * e₆) / 10 = k := by omega
    have hu : (300 * ((X + 5 * e₅ + 2 * e₆) / 10) + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ - Y) / 390 = m := by
      have hm' := hm
      rw [hv] at hm'
      rw [hv]; omega
    rw [hu, hv] at hch
    have hXk : X = 10 * k - 5 * e₅ - 2 * e₆ := by omega
    have hYm : Y = -390 * m + 300 * k + OMA.S_arxiv_2205_08197.shift e₃ e₄ e₅ e₆ := by
      rw [hv] at hm; omega
    refine ⟨(m, k), ⟨hch, ?_, hXk, hYm⟩, ?_⟩
    · have := key m k
      rw [← hXk, ← hYm] at this
      simp only
      linarith
    · rintro ⟨u', v'⟩ ⟨_, _, hX', hY'⟩
      simp only at hX' hY'
      ext
      · simp only; omega
      · simp only; omega


