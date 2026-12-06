import OMAStatements.S_arxiv_2201_00410

-- Problem: Thresholds and more bands of A.C. spectrum for the Molchanov--Vainberg Schrödinger operator with a more general long range condition
-- Upstream: formal-conjectures statements/arxiv-2201.00410.lean:0 (declaration OMA.S_arxiv_2201_00410.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Polynomial.Chebyshev in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ hκ x y hx hy
  have comp : ∀ a : ℕ, ∀ z : ℝ, (U ℝ ((a : ℤ) * κ - 1)).eval z =
      (U ℝ ((κ : ℤ) - 1)).eval z * (U ℝ ((a : ℤ) - 1)).eval ((T ℝ κ).eval z) := by
    intro a
    have hpoly : U ℝ ((a : ℤ) * κ - 1) = U ℝ ((κ : ℤ) - 1) * (U ℝ ((a : ℤ) - 1)).comp (T ℝ κ) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := Set.Ioo (-1 : ℝ) 1)
      · intro z hz
        simp only [Set.mem_setOf_eq, eval_mul, eval_comp]
        obtain ⟨θ, hθ, hsin⟩ : ∃ θ : ℝ, Real.cos θ = z ∧ 0 < Real.sin θ :=
          ⟨Real.arccos z, Real.cos_arccos hz.1.le hz.2.le, by
            rw [Real.sin_arccos]
            apply Real.sqrt_pos.2
            nlinarith [hz.1, hz.2]⟩
        subst hθ
        apply mul_right_cancel₀ hsin.ne'
        have hA := U_real_cos θ ((a : ℤ) * κ - 1)
        have e1 := U_real_cos θ ((κ : ℤ) - 1)
        have e2 := U_real_cos ((κ : ℝ) * θ) ((a : ℤ) - 1)
        rw [T_real_cos]
        have h3 : ((((a : ℤ) * κ - 1 : ℤ) : ℝ) + 1) * θ =
            ((((a : ℤ) - 1 : ℤ) : ℝ) + 1) * (((κ : ℤ) : ℝ) * θ) := by push_cast; ring
        have h4 : ((((κ : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = ((κ : ℤ) : ℝ) * θ := by push_cast; ring
        rw [h3] at hA
        rw [h4] at e1
        push_cast at hA e2 e1 ⊢
        linear_combination hA - e2 - ((U ℝ ((a : ℤ) - 1)).eval (Real.cos (κ * θ))) * e1
      · exact Set.Ioo_infinite (by norm_num)
    intro z
    rw [hpoly]
    simp [eval_mul, eval_comp]
  have key : ∀ α β : ℕ, (U ℝ ((α : ℤ) * κ - 1)).eval x * (U ℝ ((β : ℤ) * κ - 1)).eval y -
          (U ℝ ((α : ℤ) * κ - 1)).eval y * (U ℝ ((β : ℤ) * κ - 1)).eval x =
      (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((U ℝ ((α : ℤ) - 1)).eval ((T ℝ κ).eval x) * (U ℝ ((β : ℤ) - 1)).eval ((T ℝ κ).eval y) -
         (U ℝ ((α : ℤ) - 1)).eval ((T ℝ κ).eval y) * (U ℝ ((β : ℤ) - 1)).eval ((T ℝ κ).eval x)) := by
    intro α β
    rw [comp α x, comp β y, comp α y, comp β x]
    ring
  constructor
  · intro h
    have h12 := h 1 2 le_rfl (by norm_num)
    rw [key] at h12
    have e1 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have e2 : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
    rw [e1, e2, U_zero, U_one] at h12
    simp only [eval_one, eval_mul, eval_X, eval_ofNat] at h12
    rcases mul_eq_zero.1 h12 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · right; right
      linarith
  · intro h α β _ _
    rw [key]
    rcases h with h | h | h
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring


