import OMAStatements.S_mo_395499
import Mathlib

open OMA.S_mo_395499 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, h⟩
  have h1 := (h 2 1 (Equiv.swap 0 1)).1
  have hempty : IsEmpty { f : ℝ → Mat 2 // ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = (1 : Equiv.Perm (Fin 2)).permMatrix ℝ ∧ f 1 = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (f t).transpose * f t = 1 } := by
    refine ⟨fun ⟨f, hc, h0, h1, ho⟩ => ?_⟩
    have hg : ContinuousOn (fun t => (f t).det) (Set.Icc 0 1) :=
      (continuous_id.matrix_det).comp_continuousOn hc
    have g0 : (f 0).det = 1 := by rw [h0]; simp
    have g1 : (f 1).det = -1 := by
      rw [h1, Matrix.det_permutation]; simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hg
    have h0mem : (0 : ℝ) ∈ Set.Icc ((fun t => (f t).det) 1) ((fun t => (f t).det) 0) := by
      simp only [g0, g1]; constructor <;> norm_num
    obtain ⟨t, ht, hzero⟩ := hivt h0mem
    have := congrArg Matrix.det (ho t ht)
    rw [Matrix.det_mul, Matrix.det_transpose] at this
    simp only [hzero] at this
    simp at this
  have : intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ) ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold intrinsic
    exact iInf_of_empty _
  rw [this] at h1
  exact absurd (top_le_iff.mp h1) (ENNReal.natCast_ne_top _)
