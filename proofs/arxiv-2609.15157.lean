import OMAStatements.S_arxiv_2609_15157

-- Problem: Spectral Gap Bounds for Langevin Dynamics in Mixed Spherical Spin Glasses
-- Upstream: formal-conjectures statements/arxiv-2609.15157.lean:0 (declaration OMA.S_arxiv_2609_15157.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  intro v
  set μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2 with hμ
  have hv : v = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := by
    have e : ∀ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 =
        (p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ((p : ℝ) * γ p ^ 2) + μ ^ 2 * γ p ^ 2 := by
      intro p _; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hμ]
    show (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 = _
    ring
  have hnn : ∀ p ∈ P, 0 ≤ γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := fun p _ => by positivity
  refine ⟨by rw [hv]; exact Finset.sum_nonneg hnn, ?_⟩
  constructor
  · intro h0
    rw [hv, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    have hall : ∀ p ∈ P, (p : ℝ) = μ := by
      intro p hp
      have h1 := h0 p hp
      have h2 : 0 < γ p ^ 2 := (hP p hp).2.2
      have h3 : ((p : ℝ) - μ) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact h
      have h4 : (p : ℝ) - μ = 0 := by simpa using h3
      linarith
    have hne : P.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hsum
      simp at hsum
    obtain ⟨p, hp⟩ := hne
    refine ⟨p, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hp, fun q hq => ?_⟩
    have : (q : ℝ) = (p : ℝ) := by rw [hall q hq, hall p hp]
    exact_mod_cast this
  · rintro ⟨p, rfl⟩
    rw [Finset.sum_singleton] at hsum
    show (∑ q ∈ ({p} : Finset ℕ), (q : ℝ) ^ 2 * γ q ^ 2) -
      (∑ q ∈ ({p} : Finset ℕ), (q : ℝ) * γ q ^ 2) ^ 2 = 0
    rw [Finset.sum_singleton, Finset.sum_singleton, hsum]
    ring
