import OMAStatements.S_mo_259119

-- Problem: Closed form for $\frac{1}{2 \pi z}\sum _{n=-\infty }^{\infty } \sum _{m=-\infty }^{\infty } e^{-z \sqrt{m^2+n^2}} \cos (m y) \cos (n x)$
-- Upstream: formal-conjectures statements/mo-259119.lean:0 (declaration OMA.S_mo_259119.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y S
  have hp : ∀ (n : ℤ) (a : ℝ), Real.cos ((n : ℝ) * (a + 2 * Real.pi)) = Real.cos ((n : ℝ) * a) := by
    intro n a
    have : (n : ℝ) * (a + 2 * Real.pi) = (n : ℝ) * a + (n : ℝ) * (2 * Real.pi) := by ring
    rw [this]
    exact Real.cos_add_int_mul_two_pi _ n
  have hn : ∀ (n : ℤ) (a : ℝ), Real.cos ((n : ℝ) * (-a)) = Real.cos ((n : ℝ) * a) := by
    intro n a; rw [mul_neg, Real.cos_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [S]
    exact tsum_congr fun n => tsum_congr fun m => by rw [hp n x]
  · simp only [S]
    exact tsum_congr fun n => tsum_congr fun m => by rw [hn n x]
  · simp only [S]
    exact tsum_congr fun n => tsum_congr fun m => by rw [hp m y]
  · simp only [S]
    exact tsum_congr fun n => tsum_congr fun m => by rw [hn m y]
