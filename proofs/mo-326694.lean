import OMAStatements.S_mo_326694
import Mathlib

open InnerProductSpace Module OMA.S_mo_326694

universe u v

theorem OMA.key (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : StrongDual ℝ E) (y : E) : inner ℝ ((energyRiesz E).symm φ) y = φ y := by
  unfold energyRiesz
  exact InnerProductSpace.toDual_symm_apply

theorem OMA.aux :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → ℝ) (u : E) (B : E →L[ℝ] StrongDual ℝ E),
      (∀ x y, B x y = B y x) →
      HasFDerivAt (fun x => fderiv ℝ f x) ((energyRiesz E).toContinuousLinearMap + B) u →
      let A := ContinuousLinearMap.id ℝ E + (energyRiesz E).symm.toContinuousLinearMap.comp B
      HasFDerivAt (energyGradient f) A u ∧ IsSelfAdjoint A ∧
      (∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y) ∧
      (∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
        (J : E →L[ℝ] F) (M : F →L[ℝ] F),
        (∀ x y, B x y = inner ℝ (M (J x)) (J y)) →
        A = ContinuousLinearMap.id ℝ E + J.adjoint.comp (M.comp J)) := by
  intro E _ _ _ f u B hB hf A
  have hA : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    simp only [A, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left]
    congr 1
    exact OMA.key E (B x) y
  refine ⟨?_, ?_, hA, ?_⟩
  · have h := ((energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt
      (x := fderiv ℝ f u)).comp u hf
    have e : (energyRiesz E).symm.toContinuousLinearMap.comp
        ((energyRiesz E).toContinuousLinearMap + B) = A := by
      ext x
      simp [A]
    rw [e] at h
    exact h
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have h1 := hA x y
    have h2 := hA y x
    change inner ℝ (A x) y = inner ℝ x (A y)
    have h3 : inner ℝ x (A y) = inner ℝ (A y) x := real_inner_comm _ _
    have h4 : inner ℝ x y = inner ℝ y x := real_inner_comm _ _
    have h5 := hB y x
    linarith
  · intro F _ _ _ J M hJ
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [hA x y, hJ x y]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left]

theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf
  exact OMA.aux E f u B hB hf
