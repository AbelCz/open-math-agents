import OMAStatements.S_mo_325410

open Matrix OMA.S_mo_325410 in
theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d C U
  classical
  have hUU : Aᴴ * selected e * A = Uᴴ * U := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [selected, Matrix.mul_diagonal, U, rows, Matrix.conjTranspose_apply]
    rw [← Finset.sum_map Finset.univ e (fun k => star (A k i) * A k j)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ Set.range e)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun k => ¬ k ∈ Set.range e),
        star (A x i) * (if x ∈ Set.range e then (1:ℂ) else 0) * A x j = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp [(Finset.mem_filter.mp hx).2]
    rw [h2, add_zero]
    have h3 : Finset.univ.filter (fun k => k ∈ Set.range e) = Finset.univ.map e := by
      ext k; simp
    rw [h3]
    apply Finset.sum_congr rfl
    intro x hx
    have : x ∈ Set.range e := by simpa using hx
    simp [this]
  have key : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
    intro t ht
    rw [Matrix.eval_charpoly]
    have h1 : Matrix.scalar (Fin m) t - C
        = diagonal (fun i => t - (d i : ℂ)) *
          (1 - (diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ) * U) := by
      have hT : diagonal (fun i => t - (d i : ℂ)) * diagonal (fun i => (t - (d i : ℂ))⁻¹)
          = (1 : Matrix (Fin m) (Fin m) ℂ) := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
      rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT, Matrix.one_mul]
      show _ - (Aᴴ * selected e * A + _) = _
      rw [hUU]
      have : (Matrix.scalar (Fin m) t : Matrix (Fin m) (Fin m) ℂ)
          = diagonal (fun i => t - (d i : ℂ)) + diagonal (fun i => (d i : ℂ)) := by
        rw [Matrix.diagonal_add]
        ext i j
        simp [Matrix.diagonal_apply]
      rw [this]
      abel
    rw [h1, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_sub_mul_comm, Matrix.mul_assoc]
  refine ⟨key, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := (Set.range fun i => (d i : ℂ))ᶜ)
  · intro t ht
    have ht' : ∀ i, t ≠ (d i : ℂ) := fun i h => ht ⟨i, h.symm⟩
    show p.eval t = C.charpoly.eval t
    rw [hp t ht', key t ht']
  · exact (Set.finite_range _).infinite_compl
