import OMAStatements.S_mo_229297

-- Problem: tail bounds for sum of n iid variables divided by power of n
-- Upstream: formal-conjectures statements/mo-229297.lean:0 (declaration OMA.S_mo_229297.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn hδ ht hL hI
  have hc0 : 0 < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set c0 : ℝ := (n : ℝ) ^ (1 + δ) with hc0def
  have hSL : MemLp (∑ i, X i) 2 μ := memLp_finset_sum' _ (fun i _ => hL i)
  have hY : MemLp (c0⁻¹ • ∑ i, X i) 2 μ := hSL.const_smul c0⁻¹
  have cheb := meas_ge_le_variance_div_sq hY ht
  have hvar : variance (c0⁻¹ • ∑ i, X i) μ = c0⁻¹ ^ 2 * ∑ i, variance (X i) μ := by
    rw [variance_smul, IndepFun.variance_sum (fun i _ => hL i)]
    intro i _ j _ hij
    exact hI (Set.mem_univ i) (Set.mem_univ j) hij
  have hmean : μ[c0⁻¹ • ∑ i, X i] = c0⁻¹ * ∑ i, ∫ u, X i u ∂μ := by
    have e : ∀ x, (c0⁻¹ • ∑ i, X i) x = c0⁻¹ * ∑ i, X i x := by
      intro x; simp [Finset.sum_apply]
    simp_rw [e]
    rw [integral_const_mul, integral_finset_sum]
    intro i _; exact (hL i).integrable one_le_two
  have hset : {ω | t ≤ |(∑ i, X i ω) / c0 - (∑ i, ∫ u, X i u ∂μ) / c0|} =
      {ω | t ≤ |(c0⁻¹ • ∑ i, X i) ω - μ[c0⁻¹ • ∑ i, X i]|} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [hmean]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hset]
  refine cheb.trans (le_of_eq ?_)
  congr 1
  rw [hvar]
  field_simp
