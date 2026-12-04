import OMAStatements.S_arxiv_2205_09213
import Mathlib

-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Disproof: N = 1, B = (1): lam = 1, beta = 0, B⁺ - B = 0 is not positive definite.

open OMA.S_arxiv_2205_09213 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro h
  have hB : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := Matrix.isSymm_one
  have hlam : IsGreatest ((fun μ => |μ|) '' spectrum ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
    simp [spectrum.one_eq, IsGreatest]
  have hbeta : IsGreatest (insert 0 {x | ∃ i j : Fin 1, i ≠ j ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = x}) 0 := by
    constructor
    · simp
    · rintro x (rfl | ⟨i, j, hij, rfl⟩)
      · exact le_rfl
      · exact absurd (Subsingleton.elim i j) hij
  have h2 := (h 1 1 1 0 hB hlam one_pos hbeta).2.1
  have hz : Bplus 1 1 0 - 1 = 0 := by
    ext i j
    simp [Bplus]
  rw [hz] at h2
  have := h2.dotProduct_mulVec_pos (x := fun _ => (1:ℝ)) (by
    intro hx; have := congrFun hx 0; simp at this)
  simp at this
