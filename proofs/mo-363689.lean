import OMAStatements.S_mo_363689
import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine OMA.S_mo_363689

lemma some_eq_some {V : Affine ℚ} {x y x' y' : ℚ} (h : V.Nonsingular x y)
    (h' : V.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx; subst hy; rfl

lemma add_eq_of_X_ne {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₃ : W.toAffine.Nonsingular x₃ y₃) (hx : x₁ ≠ x₂)
    (hX : ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (y₁ - y₂) / (x₁ - x₂) + 1 - x₁ - x₂ = x₃)
    (hY : -((y₁ - y₂) / (x₁ - x₂) * (x₃ - x₁) + y₁) - x₃ = y₃) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  rw [Point.add_of_X_ne hx]
  have hXa : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [slope_of_X_ne hx, ← hX]
    simp [addX, W]
  apply some_eq_some _ _ hXa
  rw [addY, negAddY, hXa, slope_of_X_ne hx, ← hY]
  simp [negY, W]

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have ht : W.toAffine.Nonsingular (3 / 4) (-3 / 8) := by
    rw [nonsingular_iff', equation_iff]; constructor <;> norm_num [W]
  have h₁ : W.toAffine.Nonsingular 1 1 := by
    rw [nonsingular_iff', equation_iff]; constructor <;> norm_num [W]
  have h₂ : W.toAffine.Nonsingular 1 (-2) := by
    rw [nonsingular_iff', equation_iff]; constructor <;> norm_num [W]
  have h₃ : W.toAffine.Nonsingular 35 188 := by
    rw [nonsingular_iff', equation_iff]; constructor <;> norm_num [W]
  have h₄ : W.toAffine.Nonsingular 35 (-223) := by
    rw [nonsingular_iff', equation_iff]; constructor <;> norm_num [W]
  refine ⟨?_, ht, h₁, h₂, h₃, h₄, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · apply Point.add_self_of_Y_eq
    norm_num [negY, W]
  · exact add_eq_of_X_ne ht h₁ h₄ (by norm_num) (by norm_num) (by norm_num)
  · exact add_eq_of_X_ne ht h₂ h₃ (by norm_num) (by norm_num) (by norm_num)
  · exact add_eq_of_X_ne ht h₃ h₂ (by norm_num) (by norm_num) (by norm_num)
  · exact add_eq_of_X_ne ht h₄ h₁ (by norm_num) (by norm_num) (by norm_num)
