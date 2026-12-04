import OMAStatements.S_mo_128108
import Mathlib

universe u v

theorem OMA.aux {K : Type u} {A : Type v} [CommRing K] [Ring A] [Algebra K A] (a b c d : K) (x y : A) :
    (a • x + b • y) * (c • x + d • y) -
      (c • x + d • y) * (a • x + b • y) =
      (a*d - b*c) • (x*y - y*x) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_smul, smul_sub]
  module

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  exact OMA.aux a b c d x y
