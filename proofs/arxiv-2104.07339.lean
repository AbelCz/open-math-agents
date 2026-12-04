import OMAStatements.S_arxiv_2104_07339
import Mathlib

-- Credit: @AbelCz

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q ha hli hval i
  by_contra hcon
  have hnot : a i ∉ Submodule.span ℚ {(1 : ℝ)} := by
    intro h
    rw [Submodule.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    exact hcon ⟨r, by rw [← hr, Algebra.smul_def]; simp⟩
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hφ1 : φ 1 = 0 := by
    have : φ 1 ∈ (Submodule.span ℚ {(1 : ℝ)}).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span rfl)
    rw [hmap] at this
    simpa using this
  have hφq : ∀ r : ℚ, φ (r : ℝ) = 0 := fun r => by
    have : (r : ℝ) = r • (1 : ℝ) := by rw [Algebra.smul_def]; simp
    rw [this, map_smul, hφ1, smul_zero]
  set P : MvPolynomial (Fin 2) ℚ := ∑ j, MvPolynomial.C (φ (a j)) * Q j with hP
  have hP0 : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    have hx' : ∀ j, ∃ n : ℕ, (n : ℚ) = x j := fun j => hx j (Set.mem_univ _)
    choose n hn using hx'
    have hxe : x = ![(n 0 : ℚ), (n 1 : ℚ)] := by
      funext j; fin_cases j <;> simp [hn]
    rw [hxe]
    obtain ⟨r, hr⟩ := hval (n 0) (n 1)
    have hcomp : (![((n 0 : ℕ) : ℝ), ((n 1 : ℕ) : ℝ)] : Fin 2 → ℝ) =
        algebraMap ℚ ℝ ∘ ![(n 0 : ℚ), (n 1 : ℚ)] := by
      funext j; fin_cases j <;> simp
    have hev : ∀ j, MvPolynomial.aeval ![((n 0 : ℕ) : ℝ), ((n 1 : ℕ) : ℝ)] (Q j) =
        ((MvPolynomial.eval ![(n 0 : ℚ), (n 1 : ℚ)] (Q j) : ℚ) : ℝ) := fun j => by
      rw [hcomp, MvPolynomial.aeval_algebraMap_apply]
      simp
    simp only [hev] at hr
    have h1 := congrArg φ hr
    rw [hφq r, map_sum] at h1
    have h2 : ∀ j, φ (a j * ((MvPolynomial.eval ![(n 0 : ℚ), (n 1 : ℚ)] (Q j) : ℚ) : ℝ)) =
        φ (a j) * MvPolynomial.eval ![(n 0 : ℚ), (n 1 : ℚ)] (Q j) := fun j => by
      have : a j * ((MvPolynomial.eval ![(n 0 : ℚ), (n 1 : ℚ)] (Q j) : ℚ) : ℝ) =
          (MvPolynomial.eval ![(n 0 : ℚ), (n 1 : ℚ)] (Q j)) • a j := by
        rw [Algebra.smul_def, mul_comm]; rfl
      rw [this, map_smul, smul_eq_mul, mul_comm]
    simp only [h2] at h1
    rw [hP, map_zero]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    exact h1
  have : ∀ j, φ (a j) = 0 := by
    have := Fintype.linearIndependent_iff.1 hli (fun j => φ (a j)) (by
      rw [← hP0, hP]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.C_mul'])
    exact this
  exact hφ (this i)
