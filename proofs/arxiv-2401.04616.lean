import OMAStatements.S_arxiv_2401_04616
import Mathlib
-- Credit: @AbelCz
open OMA.S_arxiv_2401_04616 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  simp only [rootMonomial, tildePsi, simpleRoot, y, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ((-1 : ℤ) - 1) = -2 := by norm_num
  have e2 : ((-1 : ℤ) + 1) = 0 := by norm_num
  have e3 : ((-2 : ℤ) - 1) = -3 := by norm_num
  have e4 : ((-2 : ℤ) + 1) = -1 := by norm_num
  have e5 : ((0 : ℤ) - 1) = -1 := by norm_num
  have e6 : ((0 : ℤ) + 1) = 1 := by norm_num
  have e7 : ((-3 : ℤ) + 1) = -2 := by norm_num
  have e8 : ((-1 : ℤ) + 1) = 0 := e2
  simp only [e1, e2, e3, e4, e5, e6, e7, e8]
  abel
