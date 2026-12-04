import OMAStatements.S_mo_484620
import Mathlib

namespace Fab3
open OMA.S_mo_484620 WeierstrassCurve.Affine

theorem y_ne_zero {K : Type*} [Field K] (lam y : K)
    (hl : lam ^ 2 = lam + 1) (hy : y ^ 2 = 1 + lam) : y ≠ 0 := by
  intro e
  exact one_ne_zero (show (1 : K) = 0 by linear_combination hl - (lam - 2) * (y * e - hy))

theorem negY_ne {K : Type*} [Field K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 = lam + 1) (hy : y ^ 2 = 1 + lam) :
    y ≠ (legendre lam).toAffine.negY (-1) y := by
  intro e
  simp only [negY, legendre] at e
  exact y_ne_zero lam y hl hy (by linear_combination y * h3 - e)

theorem nonsing {K : Type*} [Field K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 = lam + 1) (hy : y ^ 2 = 1 + lam) :
    (legendre lam).toAffine.Nonsingular (-1) y := by
  rw [nonsingular_iff]
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    simp only [legendre]
    linear_combination hy + (1 + lam) * h3
  · exact negY_ne h3 lam y hl hy

theorem addX_eq {K : Type*} [Field K] [DecidableEq K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 = lam + 1) (hy : y ^ 2 = 1 + lam) :
    (legendre lam).toAffine.addX (-1) (-1) ((legendre lam).toAffine.slope (-1) (-1) y y) = -1 := by
  have hneg := negY_ne h3 lam y hl hy
  have hsl := slope_of_Y_ne (W := (legendre lam).toAffine) (x₁ := (-1 : K)) (x₂ := -1) rfl hneg
  have key : (legendre lam).toAffine.slope (-1) (-1) y y *
      (y - (legendre lam).toAffine.negY (-1) y) =
      3 * (-1 : K) ^ 2 + 2 * (legendre lam).toAffine.a₂ * (-1) + (legendre lam).toAffine.a₄ -
        (legendre lam).toAffine.a₁ * y := by
    rw [hsl]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hneg)
  generalize (legendre lam).toAffine.slope (-1) (-1) y y = l at key ⊢
  simp only [negY, addX, legendre] at key ⊢
  have h1 : l * y = 1 := by linear_combination 2 * key - (l * y - 3 - 2 * lam) * h3
  have h2 : l ^ 2 * (1 + lam) = 1 := by linear_combination (l * y + 1) * h1 - l ^ 2 * hy
  have h4 : (1 + lam) ^ 2 = -1 := by linear_combination hl + (lam + 1) * h3
  linear_combination (-(1 + lam)) * h2 + l ^ 2 * h4 + h3

theorem triple {K : Type*} [Field K] [DecidableEq K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 = lam + 1) (hy : y ^ 2 = 1 + lam)
    (hns : (legendre lam).toAffine.Nonsingular (-1) y) :
    (3 : ℕ) • (Point.some (-1) y hns) = 0 := by
  have hneg := negY_ne h3 lam y hl hy
  have hadd := Point.add_self_of_Y_ne (h₁ := hns) hneg
  have hx : (Point.some (-1) y hns + Point.some (-1) y hns).xRep = (Point.some (-1) y hns).xRep := by
    rw [hadd, Point.xRep_some, Point.xRep_some, addX_eq h3 lam y hl hy]
  rcases Point.xRep_eq_xRep_iff.mp hx with h | h
  · have h0 : Point.some (-1) y hns = 0 := by simpa using h
    exact absurd h0 (Point.some_ne_zero hns)
  · have e : (3 : ℕ) • (Point.some (-1) y hns) =
        (Point.some (-1) y hns + Point.some (-1) y hns) + Point.some (-1) y hns := by abel
    rw [e, h, neg_add_cancel]

end Fab3

open Fab3 OMA.S_mo_484620 WeierstrassCurve.Affine in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
    have e : ((3 : ℕ) : ZMod 3) = 0 := CharP.cast_eq_zero _ _
    have e2 := congrArg (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) e
    rw [map_natCast, map_zero] at e2
    exact_mod_cast e2
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod 3))
    (n := 2) (by norm_num)
  have hl : (-(1 + s)) ^ 2 = -(1 + s) + 1 := by linear_combination hs + s * h3
  generalize -(1 + s) = lam at hl
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 + lam) (n := 2) (by norm_num)
  have hl0 : lam ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : AlgebraicClosure (ZMod 3)) = 0 by
      linear_combination (-1) * hl + (lam - 1) * e)
  have hl1 : lam ≠ 1 := by
    intro e
    exact one_ne_zero (show (1 : AlgebraicClosure (ZMod 3)) = 0 by
      linear_combination (-1) * hl + lam * e)
  have hns := nonsing h3 lam y hl hy
  have h3P := triple h3 lam y hl hy hns
  have hP0 := Point.some_ne_zero hns
  have hord : IsOrdinary 3 (legendre lam) := ⟨Point.some (-1) y hns, hP0, h3P⟩
  have hc := h 3 (by norm_num) lam hl0 hl1 hord 0 (Point.some (-1) y hns) (Or.inr (by simp))
  rw [addOrderOf_eq_prime h3P hP0] at hc
  exact absurd hc (by decide)
