import OMAStatements.S_arxiv_2403_10350

-- Problem: On the product of periodic distributions. Product in shift-invariant spaces
-- Upstream: formal-conjectures statements/arxiv-2403.10350.lean:0 (declaration OMA.S_arxiv_2403_10350.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2403_10350 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  let K : Set (Fin 3 → ℝ) := {x | 0 < x 0}
  have hK : IsCone K := by
    refine ⟨by simp [K], ?_⟩
    intro x hx r hr
    simp only [K, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    positivity
  obtain ⟨C, _, hn⟩ := h 3 le_rfl K K hK hK (by
    intro x hx hx'
    simp only [K, Set.mem_setOf_eq, Pi.neg_apply] at hx hx'
    linarith)
  obtain ⟨s, hs, _⟩ := hn ![2, 0, 0]
  let f : ℕ → (Fin 3 → ℤ) := fun m => ![1, (m : ℤ), 0]
  have hf : Function.Injective f := by
    intro a b hab
    have := congrFun hab 1
    simpa [f] using this
  have hmem : ∀ m, f m ∈ (s : Set (Fin 3 → ℤ)) := by
    intro m
    rw [Finset.mem_coe, hs]
    simp [K, f, latticeVector]
  exact (Set.infinite_of_injective_forall_mem hf hmem) s.finite_toSet
