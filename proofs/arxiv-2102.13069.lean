import OMAStatements.S_arxiv_2102_13069

-- Problem: Proof of the Contiguity Conjecture and Lognormal Limit for the Symmetric Perceptron
-- Upstream: formal-conjectures statements/arxiv-2102.13069.lean:0 (declaration OMA.S_arxiv_2102_13069.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2102_13069 in
theorem son16_pc (m n : ℕ) (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) = ∑ G : SignMatrix m n, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  unfold pairCount partitionCount
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro G _
  by_cases h : A G
  · simp only [h, true_and, if_true]
    rw [Finset.card_filter]; push_cast; rfl
  · simp [h]

open OMA.S_arxiv_2102_13069 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ hn hκ hpos
  have h1 := son16_pc m n κ A
  have h2 := son16_pc m n κ (fun _ => True)
  simp only [if_true] at h2
  rw [h1, h2]
  unfold uniformMean
  have hN : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (SignMatrix m n) := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [div_div_div_cancel_right₀ hN]
