import OMAStatements.S_mo_331472
import Mathlib

open OMA.S_mo_331472 in
theorem OMA.solution : type_of% @OMA.S_mo_331472.main := by
  intro n z
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
  · intro σ
    unfold divisorPolynomial
    exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i))
  · intro t
    unfold divisorPolynomial
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
