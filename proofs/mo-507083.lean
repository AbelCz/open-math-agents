import OMAStatements.S_mo_507083

-- Problem: Polynomial that factorizes into product of linear terms only on hyperplanes
-- Upstream: formal-conjectures statements/mo-507083.lean:0 (declaration OMA.S_mo_507083.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨MvPolynomial.C 2 * (t^4 + 16 * x^2 * t^2 + 21 * x * y * t^2 - 4 * y^2 * t^2
      + 36 * x^3 * y - 36 * x * y^3), ?_, ?_, ?_⟩
  · intro a b
    simp [x, y, t, L, Fin.prod_univ_four]
    ring
  · intro z i
    fin_cases i
    · constructor
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = -(3 * z 0) := by linarith
        rw [h2]; ring
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = 3 * z 0 := by linarith
        rw [h2]; ring
    · constructor
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = -(3 * z 1) := by linarith
        rw [h2]; ring
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = 3 * z 1 := by linarith
        rw [h2]; ring
    · constructor
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = -(2 * (z 0 + z 1)) := by linarith
        rw [h2]; ring
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = 2 * (z 0 + z 1) := by linarith
        rw [h2]; ring
    · constructor
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = -(2 * (z 0 - z 1)) := by linarith
        rw [h2]; ring
      · intro h
        simp [x, y, t, L, Fin.prod_univ_four] at h ⊢
        have h2 : z 2 = 2 * (z 0 - z 1) := by linarith
        rw [h2]; ring
  · rintro ⟨c, a, b, d, h⟩
    have key : ∀ s : ℝ, 2 * (s^4 + 16 * s^2) =
        c * ∏ i, (a i + d i * s) := by
      intro s
      have := congrArg (MvPolynomial.eval ![1, 0, s]) h
      simpa [x, y, t, Fin.prod_univ_four, mul_comm] using this
    have hroot : ∀ i, a i = 0 ∨ d i = 0 := by
      intro i
      by_cases hd : d i = 0
      · exact Or.inr hd
      · left
        have h0 := key (-(a i) / d i)
        have hz : ∏ j, (a j + d j * (-(a i) / d i)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          field_simp
          ring
        rw [hz, mul_zero] at h0
        have : (-(a i) / d i)^2 * ((-(a i) / d i)^2 + 16) = 0 := by linarith
        have h3 : (-(a i) / d i)^2 + 16 ≠ 0 := by positivity
        have h4 : (-(a i) / d i)^2 = 0 := by
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h h3
        have : -(a i) / d i = 0 := by simpa using h4
        rcases div_eq_zero_iff.mp this with h | h
        · linarith
        · exact absurd h hd
    have h1 := key 1
    have h2 := key 2
    simp only [Fin.prod_univ_four] at h1 h2
    rcases hroot 0 with h0 | h0 <;> rcases hroot 1 with h1' | h1' <;>
      rcases hroot 2 with h2' | h2' <;> rcases hroot 3 with h3' | h3' <;>
      simp only [h0, h1', h2', h3'] at h1 h2 <;>
      first
      | (have : (160:ℝ) = 1 * 34 := by linear_combination h2 - 1 * h1
         norm_num at this)
      | (have : (160:ℝ) = 2 * 34 := by linear_combination h2 - 2 * h1
         norm_num at this)
      | (have : (160:ℝ) = 4 * 34 := by linear_combination h2 - 4 * h1
         norm_num at this)
      | (have : (160:ℝ) = 8 * 34 := by linear_combination h2 - 8 * h1
         norm_num at this)
      | (have : (160:ℝ) = 16 * 34 := by linear_combination h2 - 16 * h1
         norm_num at this)
