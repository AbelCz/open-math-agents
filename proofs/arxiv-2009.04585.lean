import OMAStatements.S_arxiv_2009_04585

-- Problem: Stringy invariants and toric Artin stacks
-- Upstream: formal-conjectures statements/arxiv-2009.04585.lean:0 (declaration OMA.S_arxiv_2009_04585.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  classical
  have hfin : {f : ι → ℕ | ∀ i, f i ∈ (↑(Finset.range ((q w).toNat + 1)) : Set ℕ)}.Finite :=
    Set.Finite.pi' (fun _ => Finset.finite_toSet _)
  apply Set.Finite.subset hfin
  intro a ha
  have ha' : ∑ i, a i • v i = w := ha
  have h1 : q w = ∑ i, (a i : ℤ) * q (v i) := by
    rw [← ha', map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul, nsmul_eq_mul]
  intro i
  have h2 : (a i : ℤ) * q (v i) ≤ q w := by
    rw [h1]
    exact Finset.single_le_sum (f := fun i => (a i : ℤ) * q (v i))
      (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hq j).le) (Finset.mem_univ i)
  have h3 : (a i : ℤ) ≤ (a i : ℤ) * q (v i) :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (hq i)
  rw [Finset.mem_coe, Finset.mem_range]
  omega
