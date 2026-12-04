import OMAStatements.S_arxiv_2507_22381

-- Problem: Interrelation among Solvable Potentials and Extensions of SWKB Quantization Condition
-- Upstream: formal-conjectures statements/arxiv-2507.22381.lean:0 (declaration OMA.S_arxiv_2507_22381.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω a
  have hadef : a = Real.sqrt (2 * (n : ℝ) / ω) := rfl
  clear_value a
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at hadef
    subst hadef
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := by rw [hadef]; exact Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := by rw [hadef]; exact Real.sq_sqrt (by positivity)
  have hf : ∀ z : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2) =
      Real.sqrt (2 * (n : ℝ) * ω) * (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (z / a) := by
    intro z
    show _ = Real.sqrt (2 * (n : ℝ) * ω) * Real.sqrt (1 - (z / a) ^ 2)
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [div_pow, ha2]
    field_simp
  have hprod : Real.sqrt (2 * (n : ℝ) * ω) * a = 2 * n := by
    rw [hadef, ← Real.sqrt_mul (by positivity),
      show 2 * (n : ℝ) * ω * (2 * (n : ℝ) / ω) = (2 * (n : ℝ)) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
  simp_rw [hf]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x : ℝ => Real.sqrt (1 - x ^ 2)) ha.ne',
    neg_div, div_self ha.ne', integral_sqrt_one_sub_sq, smul_eq_mul]
  linear_combination (Real.pi / 2) * hprod
