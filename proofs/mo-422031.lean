import OMAStatements.S_mo_422031

-- Problem: Centraliser of a maximal $k$-split torus of a reductive $k$-group
-- Upstream: formal-conjectures statements/mo-422031.lean:0 (declaration OMA.S_mo_422031.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No skip, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  classical
  intro h
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hR : g ∈ {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) | ∀ s ∈ OMA.S_mo_422031.Sk, g * s = s * g} := by
    intro s hs
    obtain ⟨t, ht⟩ := hs
    have : t = 1 := Subsingleton.elim _ _
    subst this
    have : s = 1 := by
      apply Subtype.ext
      rw [ht]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_422031.diag]
    rw [this]; simp
  rw [← h] at hR
  have : Infinite OMA.S_mo_422031.K := inferInstance
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset OMA.S_mo_422031.K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have hx0 : x ≠ 0 := hx.1
  have := hR (Units.mk0 x hx0)
  have h01 := congrFun (congrFun this 0) 1
  simp [OMA.S_mo_422031.diag, g, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hxx : x * x = 1 := by
    have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    rw [h01] at h1; exact h1
  have h2 : (2 : OMA.S_mo_422031.K) = 0 := CharTwo.two_eq_zero
  have h3 : (x - 1) ^ 2 = 0 := by linear_combination hxx + (1 - x) * h2
  exact hx.2 (sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h3))
