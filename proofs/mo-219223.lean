import OMAStatements.S_mo_219223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx i j hij
    exact lt_trans hε (hx i j hij)
  · intro h
    have hmem : (![0, ε / 2] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Real.dist_eq] at hij ⊢ <;> intro h0 <;> linarith
    rw [← h] at hmem
    have := hmem 0 1 (by decide)
    rw [Real.dist_eq] at this
    simp at this
    rw [abs_of_pos (by linarith)] at this
    linarith
