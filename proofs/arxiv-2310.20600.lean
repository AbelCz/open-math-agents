import OMAStatements.S_arxiv_2310_20600

-- Problem: Finiteness properties for Shimura curves and modified diagonal cycles
-- Upstream: formal-conjectures statements/arxiv-2310.20600.lean:0 (declaration OMA.S_arxiv_2310_20600.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20600.main := by
  intro ι S q e hq he
  have h1 : (∏ i ∈ S, q i ^ e i) * (∏ i ∈ S, (1 + 1 / q i)) / 2 ^ S.card =
      ∏ i ∈ S, (q i ^ e i * (1 + 1 / q i) / 2) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1, ← Finset.prod_const (b := (3 / 2 : ℚ)) (s := S)]
  apply Finset.prod_le_prod
  · intro i _; norm_num
  · intro i hi
    have hq2 := hq i hi
    have hqpos : 0 < q i := by linarith
    have hpow : q i ≤ q i ^ e i := by
      calc q i = q i ^ 1 := (pow_one _).symm
        _ ≤ q i ^ e i := pow_le_pow_right₀ (by linarith) (he i hi)
    have h2 : q i * (1 + 1 / q i) = q i + 1 := by field_simp
    have h3 : q i ^ e i * (1 + 1 / q i) ≥ q i * (1 + 1 / q i) := by
      apply mul_le_mul_of_nonneg_right hpow
      positivity
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2)]
    linarith


