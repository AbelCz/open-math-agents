import OMAStatements.S_arxiv_2010_01759
import Mathlib

open PowerSeries

open OMA.S_arxiv_2010_01759 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759.main := by
  intro n r s _ γ
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  unfold kSeries
  have h1 : ((1 : PowerSeries (MvPolynomial (Fin n) ℤ)) - X) ^ r =
      ((loweringUnit (MvPolynomial (Fin n) ℤ)) ^ (r : ℤ)).val := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rw [← mul_assoc, h1, ← Units.val_mul, ← zpow_add]
  congr 3
  push_cast
  ring
