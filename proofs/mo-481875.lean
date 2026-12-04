import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  have hs : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg _
  have hg : Real.sqrt ((5 + Real.sqrt 29) / 2) ^ 2 = (5 + Real.sqrt 29) / 2 :=
    Real.sq_sqrt (by positivity)
  generalize Real.sqrt ((5 + Real.sqrt 29) / 2) = g at hg
  generalize Real.sqrt 29 = s at hs hs0 hg
  have h3 : g ^ 6 = 70 + 13 * s := by
    have : g ^ 6 = (g ^ 2) ^ 3 := by ring
    rw [this, hg]
    linear_combination ((5 + s) / 8 + 5 / 4) * hs
  have h12 : g ^ 12 = 9801 + 1820 * s := by
    have : g ^ 12 = (g ^ 6) ^ 2 := by ring
    rw [this, h3]
    linear_combination 169 * hs
  have hinv : (9801 + 1820 * s)⁻¹ = 9801 - 1820 * s := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-3312400 : ℝ) * hs
  have e1 : g ^ (12 : ℤ) = g ^ 12 := by norm_cast
  have e2 : g ^ (-12 : ℤ) = (g ^ 12)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  rw [e1, e2, h12, hinv]
  ring
