import OMAStatements.S_mo_375795
import Mathlib

open OMA.S_mo_375795 in
theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have hM : ∀ x y z : Bool, (2 ≤ x.toNat + y.toNat + z.toNat) ↔
      ((x || y) = true ∧ (x || z) = true ∧ (y || z) = true) := by decide
  have hW : ∀ x y z : Bool, (x.toNat + y.toNat + z.toNat ≤ 1) ↔
      ((!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) := by decide
  refine exists_congr (fun b => ?_)
  unfold feasible cnf blackCount
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun t ht => (hM _ _ _).mp (h1 t ht), fun t ht => (hW _ _ _).mp (h2 t ht)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t ht => (hM _ _ _).mpr (h1 t ht), fun t ht => (hW _ _ _).mpr (h2 t ht)⟩
