import OMAStatements.S_mo_482125
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 one_pos
  have hd : ∀ θ : ℝ, 0 ≤ θ → HasDerivAt (fun θ : ℝ => (1 + θ)⁻¹) (-((1 + θ) ^ 2)⁻¹) θ := by
    intro θ hθ
    have h1 : HasDerivAt (fun θ : ℝ => 1 + θ) 1 θ := (hasDerivAt_id θ).const_add 1
    have := h1.inv (by linarith)
    refine this.congr_deriv ?_
    rw [neg_div, one_div]
  refine ⟨fun θ => (1 + θ)⁻¹, ?_, by simp, ?_⟩
  · intro θ hθ
    refine ⟨(hd θ hθ).differentiableAt, ?_⟩
    rw [(hd θ hθ).deriv]
    have : (1 + θ) ≠ 0 := by linarith
    field_simp
    ring
  · rw [(hd 0 le_rfl).deriv]; simp
