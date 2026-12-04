import OMAStatements.S_mo_201517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 hs
  have h1 := hs 1 (by norm_num)
  have h2 := hs 2 (by norm_num)
  have h3 := hs 3 (by norm_num)
  have h4 := hs 4 (by norm_num)
  have e1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have e2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have e3 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have e4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  simp [h0] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove,
    Matrix.submatrix]
  field_simp
  ring
