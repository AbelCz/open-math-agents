import OMAStatements.S_mo_272730
import Mathlib
-- Credit: @AbelCz
open OMA.S_mo_272730 in
theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  have hcoord : ∀ i : Fin 4, i ≠ 0 → ∀ x, cusp x i = 0 := by
    intro i hi x
    fin_cases i
    · exact absurd rfl hi
    all_goals simp [cusp]
  have hc0 : ∀ x, cusp x 0 = |x 0| := by intro x; simp [cusp]
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [hc0]; fun_prop
    · simp only [hcoord i hi]; exact continuous_const
  · intro hd
    have h1 : DifferentiableAt ℝ (fun t : ℝ => cusp (Pi.single 0 t) 0) 0 := by
      have h2 : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 0 t : Fin 4 → ℝ)) 0 := by
        apply differentiableAt_pi.2
        intro i
        by_cases hi : i = 0
        · subst hi; simpa using differentiableAt_id
        · simp [Pi.single_apply, hi]
      have h3 : DifferentiableAt ℝ cusp (Pi.single 0 (0 : ℝ) : Fin 4 → ℝ) := by simpa using hd
      have := (differentiableAt_pi.1 (h3.comp (0 : ℝ) h2)) 0
      exact this
    have h4 : (fun t : ℝ => cusp (Pi.single 0 t) 0) = fun t => |t| := by
      funext t; rw [hc0]; simp
    rw [h4] at h1
    exact not_differentiableAt_abs_zero h1
  · intro x hx
    have hdiff : DifferentiableAt ℝ cusp x := by
      apply differentiableAt_pi.2
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [hc0]
        have hp : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).differentiableAt
        exact (differentiableAt_abs hx).comp x hp
      · simp only [hcoord i hi]; exact differentiableAt_const _
    refine ⟨hdiff, ?_⟩
    have hF := hdiff.hasFDerivAt
    have hrow : ∀ j : Fin 4, (fderiv ℝ cusp x) (Pi.single j 1) 1 = 0 := by
      intro j
      have h1 := (hasFDerivAt_pi'.1 hF) 1
      have h2 : HasFDerivAt (fun y => cusp y 1) (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) x := by
        have : (fun y => cusp y 1) = fun _ => (0 : ℝ) := by
          funext y; exact hcoord 1 (by decide) y
        rw [this]; exact hasFDerivAt_const _ _
      have h3 := h1.unique h2
      have := congrArg (fun L => L (Pi.single j (1 : ℝ))) h3
      simpa using this
    apply Matrix.det_eq_zero_of_row_eq_zero 1
    intro j
    simp [LinearMap.toMatrix_apply, hrow j]
