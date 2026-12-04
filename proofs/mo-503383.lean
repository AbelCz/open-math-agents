import OMAStatements.S_mo_503383

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  have hE : ∀ (M : A) (t : ℝ), HasDerivAt (fun u : ℝ => NormedSpace.exp (u • M)) (M * NormedSpace.exp (t • M)) t :=
    fun M t => hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t
  have hf : (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) =
      fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y)) := by
    funext t; simp [neg_smul, smul_neg]
  rw [hf]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y)))
      ((X * NormedSpace.exp (t • X)) * NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y))
        + NormedSpace.exp (t • X) * (Y * NormedSpace.exp (t • Y)) * NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y))
        + NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * ((-X) * NormedSpace.exp (t • (-X))) * NormedSpace.exp (t • (-Y))
        + NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-X)) * ((-Y) * NormedSpace.exp (t • (-Y)))) t := by
    intro t
    have := (((hE X t).mul (hE Y t)).mul (hE (-X) t)).mul (hE (-Y) t)
    refine HasDerivAt.congr_deriv this ?_
    simp only [Pi.mul_apply]
    noncomm_ring
  have h2 := funext fun t : ℝ => (h1 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
  have h3 : HasDerivAt (fun t : ℝ =>
      ((X * NormedSpace.exp (t • X)) * NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y))
        + NormedSpace.exp (t • X) * (Y * NormedSpace.exp (t • Y)) * NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (-Y))
        + NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * ((-X) * NormedSpace.exp (t • (-X))) * NormedSpace.exp (t • (-Y))
        + NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) * NormedSpace.exp (t • (-X)) * ((-Y) * NormedSpace.exp (t • (-Y)))))
      ((2:ℝ) • (X * Y - Y * X)) 0 := by
    have e1 := (((((hE X 0).const_mul X).mul (hE Y 0)).mul (hE (-X) 0)).mul (hE (-Y) 0))
    have e2 := (((hE X 0).mul ((hE Y 0).const_mul Y)).mul (hE (-X) 0)).mul (hE (-Y) 0)
    have e3 := (((hE X 0).mul (hE Y 0)).mul ((hE (-X) 0).const_mul (-X))).mul (hE (-Y) 0)
    have e4 := (((hE X 0).mul (hE Y 0)).mul (hE (-X) 0)).mul ((hE (-Y) 0).const_mul (-Y))
    refine HasDerivAt.congr_deriv (((e1.add e2).add e3).add e4) ?_
    simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero]
    rw [two_smul]
    noncomm_ring
  exact h3.deriv
