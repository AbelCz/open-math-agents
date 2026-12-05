import OMAStatements.S_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have h1 : ∑ i ∈ S, Complex.exp (Complex.I * θ i) = (S.card : ℂ) + ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have h2 : ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤ ∑ i ∈ S, |θ i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
  have h3 : ‖(S.card : ℂ)‖ = S.card := by simp
  have h4 := norm_sub_norm_le ((S.card : ℂ)) (-(∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)))
  rw [h1]
  have h5 : ‖(S.card : ℂ) - -(∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1))‖ =
      ‖(S.card : ℂ) + ∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ := by rw [sub_neg_eq_add]
  rw [norm_neg, h3, h5] at h4
  linarith
