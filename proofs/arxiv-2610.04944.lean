import OMAStatements.S_arxiv_2610_04944

-- Problem: Near-Optimal Complexity of Finite-Sum Nonconvex-Strongly-Concave Minimax Optimization
-- Upstream: formal-conjectures statements/arxiv-2610.04944.lean:0 (declaration OMA.S_arxiv_2610_04944.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2610_04944 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  have hg : Continuous (fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have hpot : ∀ t : ℝ, HasDerivAt potential (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t := by
    intro t
    have h := ((hg.integral_hasStrictDerivAt 1 t).hasDerivAt).const_mul 120
    exact h
  have hderiv : deriv potential = fun t : ℝ => 120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)) :=
    funext fun t => (hpot t).deriv
  have hsec : ∀ t : ℝ, HasDerivAt (deriv potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hderiv]
    have hne : (1 + t ^ 2) ≠ 0 := by positivity
    have h := (((((hasDerivAt_id' t).pow 2).mul ((hasDerivAt_id' t).sub_const 1)).div
      (((hasDerivAt_id' t).pow 2).const_add 1) hne).const_mul 120)
    refine h.congr_deriv ?_
    try simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    field_simp
    ring
  have h1 : potential 1 = 0 := by
    unfold potential
    simp
  have hnn : ∀ t : ℝ, 0 ≤ potential t := by
    intro t
    unfold potential
    rcases le_total 1 t with h | h
    · exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg h (fun u hu =>
        div_nonneg (mul_nonneg (sq_nonneg u) (by linarith [hu.1])) (by positivity)))
    · rw [intervalIntegral.integral_symm t 1, ← intervalIntegral.integral_neg]
      refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg h (fun u hu => ?_))
      have : -(u ^ 2 * (u - 1) / (1 + u ^ 2)) = u ^ 2 * (1 - u) / (1 + u ^ 2) := by ring
      rw [this]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith [hu.2])) (by positivity)
  have h0 : potential 0 ≤ 10 := by
    have e : potential 0 = 120 * ∫ u in (0:ℝ)..1, -(u ^ 2 * (u - 1) / (1 + u ^ 2)) := by
      unfold potential
      rw [intervalIntegral.integral_symm 0 1, ← intervalIntegral.integral_neg]
    have hle : (∫ u in (0:ℝ)..1, -(u ^ 2 * (u - 1) / (1 + u ^ 2))) ≤
        ∫ u in (0:ℝ)..1, (u ^ 2 - u ^ 3) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hg.neg.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => u ^ 2 - u ^ 3).intervalIntegrable _ _)
      intro u hu
      have : -(u ^ 2 * (u - 1) / (1 + u ^ 2)) = u ^ 2 * (1 - u) / (1 + u ^ 2) := by ring
      show -(u ^ 2 * (u - 1) / (1 + u ^ 2)) ≤ u ^ 2 - u ^ 3
      rw [this]
      calc u ^ 2 * (1 - u) / (1 + u ^ 2) ≤ u ^ 2 * (1 - u) :=
            div_le_self (mul_nonneg (sq_nonneg u) (by linarith [hu.2])) (by nlinarith [sq_nonneg u])
        _ = u ^ 2 - u ^ 3 := by ring
    have hval : (∫ u in (0:ℝ)..1, (u ^ 2 - u ^ 3)) = 1 / 12 := by
      rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
        ((continuous_pow 3).intervalIntegrable _ _)]
      simp [integral_pow]
      norm_num
    rw [e]
    linarith
  refine ⟨h1, h0, ?_, ?_, ?_⟩
  · rw [hderiv]; simp
  · rw [hderiv]; simp
  · intro t
    refine ⟨hnn t, hpot t, hsec t, ?_⟩
    rw [(hsec t).deriv]
    have hp : (0:ℝ) < 1 + t ^ 2 := by positivity
    have hq1 : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t - 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    have hq2 : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t + 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [abs_le]
    constructor <;> linarith
