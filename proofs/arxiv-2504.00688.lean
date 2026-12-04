import OMAStatements.S_arxiv_2504_00688
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2504_00688 in
open MeasureTheory in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ h1 h2
  have hpt : ∀ x, ⟪(step τ (ρ₀ x) (ρ₁ x) / 2) • v₁ x + ρ₀ x • step τ (v₀ x) (v₁ x), v₁ x⟫_ℝ =
      (kinetic (ρ₁ x) (v₁ x) - kinetic (ρ₀ x) (v₀ x)) / τ +
        τ * kinetic (ρ₀ x) (step τ (v₀ x) (v₁ x)) := by
    intro x
    unfold kinetic step
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real,
      smul_eq_mul, norm_inv]
    rw [real_inner_comm (v₀ x) (v₁ x)]
    have hne : τ ≠ 0 := hτ.ne'
    have habs : |τ| ^ 2 = τ ^ 2 := sq_abs τ
    field_simp
    rw [habs]
    ring
  rw [← integral_add h1 h2]
  congr 1
  funext x
  exact hpt x
