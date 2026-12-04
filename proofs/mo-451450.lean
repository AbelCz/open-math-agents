import OMAStatements.S_mo_451450
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  have key : ∀ A : Matrix (Fin n) (Fin n) ℤ, A * A.transpose = 1 → ∀ i j, A i j ∈ Set.Icc (-1 : ℤ) 1 := by
    intro A h i j
    have h1 := congrFun (congrFun h i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    have h2 : A i j * A i j ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    have h3 : |A i j| ≤ 1 := by
      have := abs_le_one_iff_mul_self_le_one.mpr h2
      exact this
    exact abs_le.mp h3
  have hfin : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℤ) 1).Finite :=
    Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => Set.finite_Icc _ _))
  refine hfin.subset ?_
  intro A hA i _ j _
  exact key A hA.1 i j
