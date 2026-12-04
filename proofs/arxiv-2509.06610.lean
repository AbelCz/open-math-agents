import OMAStatements.S_arxiv_2509_06610

-- Problem: Fisher entropic Fokker-Planck model of monatomic rarefied gases
-- Upstream: formal-conjectures statements/arxiv-2509.06610.lean:0 (declaration OMA.S_arxiv_2509_06610.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hsum hne hp hμ hτ
  have key : ∀ e : ℝ, 0 < e → (1 / e - 1) ^ 2 * e = (1 / e - 1) + (e - 1) := by
    intro e he
    field_simp
    ring
  have hnn : ∀ i, 0 ≤ (1 / ev i - 1) ^ 2 * ev i := fun i =>
    mul_nonneg (sq_nonneg _) (hpos i).le
  have hpp : ∀ i, ev i ≠ 1 → 0 < (1 / ev i - 1) ^ 2 * ev i := by
    intro i hi
    apply mul_pos _ (hpos i)
    have h1 : 1 / ev i - 1 ≠ 0 := by
      intro h
      apply hi
      have h2 : 1 / ev i = 1 := by linarith
      have h3 := (div_eq_iff (hpos i).ne').1 h2
      linarith
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
  have hS : (∑ i, (1 / ev i - 1)) = ∑ i, (1 / ev i - 1) ^ 2 * ev i := by
    rw [Fin.sum_univ_three] at hsum
    simp only [Fin.sum_univ_three]
    rw [key _ (hpos 0), key _ (hpos 1), key _ (hpos 2)]
    linarith
  have hB : 0 < ∑ i, (1 / ev i - 1) ^ 2 * ev i := by
    obtain ⟨i, hi⟩ := hne
    have h1 := hpp i hi
    have h2 := Finset.single_le_sum (f := fun i => (1 / ev i - 1) ^ 2 * ev i)
      (fun j _ => hnn j) (Finset.mem_univ i)
    exact lt_of_lt_of_le h1 h2
  rw [hS]
  generalize (∑ i, (1 / ev i - 1) ^ 2 * ev i) = B at hB
  constructor
  · intro h
    have h1 : (p / (2 * μ) - 1 / τ) * B = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : p / (2 * μ) = 1 / τ := by linarith
      rw [div_eq_div_iff (by positivity) hτ.ne'] at h3
      rw [eq_div_iff hp.ne']
      linarith
    · exact absurd h2 hB.ne'
  · intro h
    subst h
    have h1 : 1 / (2 * μ / p) = p / (2 * μ) := by
      field_simp
    rw [h1]
