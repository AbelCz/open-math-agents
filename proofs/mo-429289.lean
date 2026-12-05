import OMAStatements.S_mo_429289
import Mathlib

open scoped Matrix
open Polynomial

open OMA.S_mo_429289 in
theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp b P Q
  haveI : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  haveI : Module.Free ℤ (OMA.S_mo_429289.CycloInt n) := Module.Free.of_basis b
  haveI : Module.Finite ℤ (OMA.S_mo_429289.CycloInt n) := Module.Finite.of_basis b
  have hN : ∀ x, Algebra.norm ℤ x = (Algebra.leftMulMatrix b x).det := Algebra.norm_eq_matrix_det b
  have hdet : P.det ≠ 0 := by
    rw [← hN]; exact fun h => hp (Algebra.norm_eq_zero_iff.mp h)
  have hmv : ∀ x y, Algebra.leftMulMatrix b x *ᵥ ⇑(b.repr y) = ⇑(b.repr (x * y)) :=
    fun x y => Algebra.leftMulMatrix_mulVec_repr b x y
  have hunit : ∀ r : OMA.S_mo_429289.CycloInt n, IsUnit (Algebra.norm ℤ r) → IsUnit r := by
    intro r hr
    rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det] at hr
    obtain ⟨g, hg⟩ := hr
    have h0 := g.val_inv
    rw [hg] at h0
    have h1 := congrArg (fun f => f 1) h0
    simp at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hdiv : p ∣ q ↔ ∀ i, P.det ∣ (P.adjugate *ᵥ ⇑(b.repr q)) i := by
    constructor
    · rintro ⟨r, rfl⟩ i
      rw [← hmv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨b.repr r i, by simp⟩
    · intro h
      choose w hw using h
      have hPw : P *ᵥ w = ⇑(b.repr q) := by
        have h1 : P.det • (P *ᵥ w) = P.det • ⇑(b.repr q) := by
          have : P.adjugate *ᵥ ⇑(b.repr q) = P.det • w := by
            ext i; simp [hw i]
          calc P.det • (P *ᵥ w) = P *ᵥ (P.det • w) := by rw [Matrix.mulVec_smul]
            _ = P *ᵥ (P.adjugate *ᵥ ⇑(b.repr q)) := by rw [this]
            _ = (P * P.adjugate) *ᵥ ⇑(b.repr q) := by rw [Matrix.mulVec_mulVec]
            _ = P.det • ⇑(b.repr q) := by rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        ext i
        have := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_left_cancel₀ hdet this
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm w), ?_⟩
      apply b.repr.injective
      ext i
      have := congrFun (hmv p (b.repr.symm (Finsupp.equivFunOnFinite.symm w))) i
      rw [← this]
      simp only [LinearEquiv.apply_symm_apply]
      rw [← hPw]
      rfl
  constructor
  · intro hass
    obtain ⟨u, rfl⟩ := hass
    refine ⟨hdiv.mp ⟨u, rfl⟩, ?_⟩
    show (Algebra.leftMulMatrix b (p * u)).det.natAbs = P.det.natAbs
    rw [← hN, ← hN, map_mul, Int.natAbs_mul]
    have : (Algebra.norm ℤ (u : OMA.S_mo_429289.CycloInt n)).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
    rw [this, mul_one]
  · rintro ⟨hd, hn⟩
    obtain ⟨r, rfl⟩ := hdiv.mpr hd
    change (Algebra.leftMulMatrix b (p * r)).det.natAbs = P.det.natAbs at hn
    rw [← hN, ← hN, map_mul, Int.natAbs_mul] at hn
    have hne : (Algebra.norm ℤ p).natAbs ≠ 0 := by
      rw [hN]; exact Int.natAbs_ne_zero.mpr hdet
    have h1 : (Algebra.norm ℤ r).natAbs = 1 := by
      have : (Algebra.norm ℤ p).natAbs * (Algebra.norm ℤ r).natAbs = (Algebra.norm ℤ p).natAbs * 1 := by
        rw [mul_one]; exact hn
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) this
    have hu := hunit r (Int.isUnit_iff_natAbs_eq.mpr h1)
    exact ⟨hu.unit, rfl⟩
