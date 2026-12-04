import OMAStatements.S_arxiv_2411_17144

-- Problem: Noncommutative Jacobi identity, and gauge theory
-- Upstream: formal-conjectures statements/arxiv-2411.17144.lean:0 (declaration OMA.S_arxiv_2411_17144.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

lemma OMA.fab_tel (c : ℤ) : ∀ p : ℕ, (1 - LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
    * ∑ j ∈ Finset.range p, LaurentPolynomial.T ((j : ℤ) - c)
    = LaurentPolynomial.T (-c) - LaurentPolynomial.T ((p : ℤ) - c) := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h : (1 - LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T ((p : ℤ) - c)
        = LaurentPolynomial.T ((p : ℤ) - c) - LaurentPolynomial.T (((p + 1 : ℕ) : ℤ) - c) := by
      rw [sub_mul, one_mul, ← LaurentPolynomial.T_add]
      congr 2
      push_cast
      ring
    rw [h]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have h : ∀ i : ℕ, (LaurentPolynomial.T M : LaurentPolynomial ℤ) * ((1 - LaurentPolynomial.T 1)
      * ∑ j ∈ Finset.range (parts i), LaurentPolynomial.T ((j : ℤ) - (i : ℤ)))
      = LaurentPolynomial.T (M - i) - LaurentPolynomial.T (M + (parts i : ℤ) - i) := by
    intro i
    rw [OMA.fab_tel, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 2
    ring
  have hS : (∑ i ∈ Finset.range N, ((LaurentPolynomial.T (M + (parts i : ℤ) - i) : LaurentPolynomial ℤ)
      - LaurentPolynomial.T (M - i)))
      = -(LaurentPolynomial.T M * ((1 - LaurentPolynomial.T 1) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), LaurentPolynomial.T ((j : ℤ) - i))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i]
    ring
  rw [hS]
  ring
