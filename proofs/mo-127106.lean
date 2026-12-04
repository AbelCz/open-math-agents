import OMAStatements.S_mo_127106
import Mathlib

namespace Fab3
open OMA.S_mo_127106

def fz : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift ![Multiplicative.ofAdd 1, 1]

def fp : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]

theorem fz_x : fz x = Multiplicative.ofAdd 1 := by
  simp [fz, x]

theorem fz_y : fz y = 1 := by
  simp [fz, y]

theorem fz_c : fz c = 1 := by
  simp [c, fz_x, fz_y]

theorem fz_w : fz w = Multiplicative.ofAdd 1 := by
  simp [w, fz_x, fz_y]

theorem ofAdd_one_ne : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by
  intro h
  have : (1 : ℤ) = 0 := h
  omega

end Fab3

open Fab3 OMA.S_mo_127106 in
theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hw : w ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
      Subgroup.subset_normalClosure (Set.mem_singleton w)
    rw [← QuotientGroup.eq_one_iff] at hw ⊢
    have h1 : (QuotientGroup.mk x : FreeGroup (Fin 2) ⧸ Subgroup.normalClosure {w}) *
        (QuotientGroup.mk y) ^ 2013 = 1 := by
      rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]; exact hw
    have h2 : (QuotientGroup.mk x : FreeGroup (Fin 2) ⧸ Subgroup.normalClosure {w}) =
        ((QuotientGroup.mk y) ^ 2013)⁻¹ := eq_inv_of_mul_eq_one_left h1
    simp only [c, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h2]
    group
  · intro h
    have h1 : fp c = 1 := by rw [h, map_one]
    have h2 : fp c = Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹ := by
      simp [c, x, y, fp]
    rw [h2] at h1
    revert h1
    decide
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have h1 := congrArg fz hg
    simp only [map_mul, map_inv, fz_c, fz_w, mul_one, mul_inv_cancel] at h1
    exact ofAdd_one_ne h1.symm
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have h1 := congrArg fz hg
    simp only [map_mul, map_inv, fz_c, fz_w, mul_one, mul_inv_cancel] at h1
    exact ofAdd_one_ne (inv_eq_one.mp h1.symm)
