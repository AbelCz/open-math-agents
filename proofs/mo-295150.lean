import OMAStatements.S_mo_295150
import Mathlib

open MvPolynomial OMA.S_mo_295150

theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  have h2 : ∀ i : Fin 7, pderiv i (2 : MvPolynomial (Fin 7) ℝ) = 0 := by
    intro i
    have e : (2 : MvPolynomial (Fin 7) ℝ) = C 2 := (map_ofNat C 2).symm
    rw [e]
    exact pderiv_C
  fin_cases i <;> fin_cases j <;>
    simp [act, fields, invariants, Fin.sum_univ_succ, pderiv_X, Pi.single_apply, Derivation.leibniz,
      Derivation.leibniz_pow, h2] <;> ring
