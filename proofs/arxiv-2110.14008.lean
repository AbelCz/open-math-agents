import OMAStatements.S_arxiv_2110_14008

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  have hj0 : ∀ x, 0 ≤ joint.val x := joint.2.1
  have hj1 : ∑ x, joint.val x = 1 := joint.2.2
  have hp0 : ∀ x, 0 ≤ π.val x := π.2.1
  have hp1 : ∑ x, π.val x = 1 := π.2.2
  have hsum : q + ∑ ξ, joint.val (ξ, false) = 1 := by
    rw [Fintype.sum_prod_type] at hj1
    simp only [Fintype.sum_bool] at hj1
    rw [Finset.sum_add_distrib] at hj1
    exact hj1
  have hf : 0 ≤ ∑ ξ, joint.val (ξ, false) := Finset.sum_nonneg fun ξ _ => hj0 _
  have hq1 : 0 ≤ 1 - q := by linarith
  calc (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0)
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        rw [hq ξ]
        refine max_le ?_ (mul_nonneg hq1 (hp0 ξ))
        have := hj0 (ξ, false)
        linarith
    _ = (1 - q) * 1 := by rw [← Finset.mul_sum, hp1]
    _ = ∑ ξ, joint.val (ξ, false) := by linarith
