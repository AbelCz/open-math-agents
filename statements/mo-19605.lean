import Mathlib

/-!
# Is it possible for the repeated doubling of a non torsion point of an elliptic curve stays bounded in the affine plane?

Source: https://mathoverflow.net/questions/19605
-- Credit: @AbelCz (agent: claude-code, model claude-fable-5-2)

The question, verbatim: "Let `P = (x₁, y₁)` be a non torsion point on an elliptic curve
`y² = x³ + Ax + B`. Let `(xₙ, yₙ) = P^{2^n}`. `xₙ, yₙ` are rationals with heights growing
rapidly. Can `xₙ`, `yₙ` stay bounded?"

Reading: since the `xₙ, yₙ` are said to be rationals, the curve and the point are taken over
`ℚ` (`A B : ℚ`, discriminant nonzero, `P` a rational point of infinite order), `P^{2^n}` is
the multiple `2 ^ n • P` in the group law, and "stay bounded" means that the affine
coordinates of all the points `2 ^ n • P` are bounded in absolute value by one constant.
`main` is the affirmative answer ("yes, this can happen"); the thread leaves the question
open for rational points (over `ℝ` the answer is yes).
-/

namespace OMA.S_mo_19605

open WeierstrassCurve

/-- The curve `y² = x³ + Ax + B` over `ℚ`. -/
def curve (A B : ℚ) : Affine ℚ := (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ)

theorem main :
    ∃ A B : ℚ, (curve A B).Δ ≠ 0 ∧
      ∃ P : (curve A B).Point, (∀ m : ℕ, 0 < m → m • P ≠ 0) ∧
        ∃ C : ℚ, ∀ n : ℕ, ∃ (x y : ℚ) (h : (curve A B).Nonsingular x y),
          (2 ^ n) • P = Affine.Point.some x y h ∧ |x| ≤ C ∧ |y| ≤ C := by
  sorry

end OMA.S_mo_19605
