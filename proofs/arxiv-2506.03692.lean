import OMAStatements.S_arxiv_2506_03692
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_03692.main := by
  intro ι _ _ T a b₀ b₁ c₀ c₁ A₀ A₁ hA₀ hA₁ hex
  intro d e y c b k
  have h1 : (T : Matrix ι ι ℝ)ᵀ * (↑T⁻¹ : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, T.inv_mul, transpose_one]
  have h2 : (↑T⁻¹ : Matrix ι ι ℝ)ᵀ * (T : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, T.mul_inv, transpose_one]
  have hb1 : b₁ = (T : Matrix ι ι ℝ) *ᵥ d := by
    show b₁ = (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₁)
    rw [mulVec_mulVec, T.mul_inv, one_mulVec]
  have hb0 : b₀ = (T : Matrix ι ι ℝ) *ᵥ e := by
    show b₀ = (T : Matrix ι ι ℝ) *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ) *ᵥ b₀)
    rw [mulVec_mulVec, T.mul_inv, one_mulVec]
  have hT : ∀ x w : ι → ℝ, x ⬝ᵥ ((T : Matrix ι ι ℝ) *ᵥ w) = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [dotProduct_mulVec, mulVec_transpose]
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (diagonal a *ᵥ v) = v ⬝ᵥ (diagonal a *ᵥ u) := by
    intro u v
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmain : ∀ x,
        x ⬝ᵥ (A₁ *ᵥ x) + 2 * (b₁ ⬝ᵥ x) + c₁ = y x ⬝ᵥ y x - c ∧
        x ⬝ᵥ (A₀ *ᵥ x) + 2 * (b₀ ⬝ᵥ x) + c₀ =
          y x ⬝ᵥ (diagonal a *ᵥ y x) - 2 * (b ⬝ᵥ y x) + k := by
    intro x
    have e1 : x ⬝ᵥ (A₁ *ᵥ x) = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) := by
      rw [hA₁, ← mulVec_mulVec, hT]
    have e2 : b₁ ⬝ᵥ x = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ d := by
      rw [dotProduct_comm, hb1, hT]
    have e3 : x ⬝ᵥ (A₀ *ᵥ x) =
        ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x)) := by
      rw [hA₀, ← mulVec_mulVec, ← mulVec_mulVec, hT]
    have e4 : b₀ ⬝ᵥ x = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x) ⬝ᵥ e := by
      rw [dotProduct_comm, hb0, hT]
    rw [e1, e2, e3, e4]
    show _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) - (d ⬝ᵥ d - c₁) ∧
      _ = ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d) ⬝ᵥ (diagonal a *ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) -
        2 * ((diagonal a *ᵥ d - e) ⬝ᵥ ((T : Matrix ι ι ℝ)ᵀ *ᵥ x + d)) +
        (d ⬝ᵥ (diagonal a *ᵥ d) - 2 * (e ⬝ᵥ d) + c₀)
    generalize (T : Matrix ι ι ℝ)ᵀ *ᵥ x = z
    constructor
    · simp only [add_dotProduct, dotProduct_add]
      rw [dotProduct_comm d z]
      ring
    · simp only [add_dotProduct, dotProduct_add, mulVec_add, sub_dotProduct]
      rw [hsym d z, dotProduct_comm (diagonal a *ᵥ d) z, dotProduct_comm (diagonal a *ᵥ d) d,
        dotProduct_comm e z]
      ring
  refine ⟨⟨?_, ?_⟩, ?_, hmain⟩
  · intro x1 x2 h
    have h' : (T : Matrix ι ι ℝ)ᵀ *ᵥ x1 = (T : Matrix ι ι ℝ)ᵀ *ᵥ x2 := add_right_cancel h
    have := congrArg (fun v => (↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ v) h'
    simp only [mulVec_mulVec, h2, one_mulVec] at this
    exact this
  · intro w
    refine ⟨(↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (w - d), ?_⟩
    show (T : Matrix ι ι ℝ)ᵀ *ᵥ ((↑T⁻¹ : Matrix ι ι ℝ)ᵀ *ᵥ (w - d)) + d = w
    rw [mulVec_mulVec, h1, one_mulVec, sub_add_cancel]
  · obtain ⟨x, hx⟩ := hex
    have := (hmain x).1
    rw [hx] at this
    have hnn : 0 ≤ y x ⬝ᵥ y x := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
