import OMAStatements.S_mo_449548
import Mathlib
open scoped InnerProductSpace ComplexConjugate

lemma spin_key (x0 X0 y0 Y0 x1 X1 y1 Y1 x2 X2 y2 Y2 x3 X3 y3 Y3 : ℂ)
    (p0 q0 r0 s0 p1 q1 r1 s1 p2 q2 r2 s2 p3 q3 r3 s3 : ℂ)
    (h0p : x0 * X0 = p0) (h0q : x0 * Y0 = q0) (h0r : y0 * X0 = r0) (h0s : y0 * Y0 = s0)
    (h1p : x1 * X1 = p1) (h1q : x1 * Y1 = q1) (h1r : y1 * X1 = r1) (h1s : y1 * Y1 = s1)
    (h2p : x2 * X2 = p2) (h2q : x2 * Y2 = q2) (h2r : y2 * X2 = r2) (h2s : y2 * Y2 = s2)
    (h3p : x3 * X3 = p3) (h3q : x3 * Y3 = q3) (h3r : y3 * X3 = r3) (h3s : y3 * Y3 = s3) :
    ((X0 * x1 + Y0 * y1) * (X2 * x3 + Y2 * y3) + (X0 * x3 + Y0 * y3) * (X2 * x1 + Y2 * y1)) *
    ((x0 * X1 + y0 * Y1) * (x2 * X3 + y2 * Y3) + (x0 * X3 + y0 * Y3) * (x2 * X1 + y2 * Y1)) =
    (p0 * p1 + r0 * q1 + q0 * r1 + s0 * s1) * (p2 * p3 + r2 * q3 + q2 * r3 + s2 * s3)
    + (p0 * p3 + r0 * q3 + q0 * r3 + s0 * s3) * (p2 * p1 + r2 * q1 + q2 * r1 + s2 * s1)
    + ((p0 * p1 + q0 * r1) * (p2 * p3 + q2 * r3) + (p0 * q1 + q0 * s1) * (r2 * p3 + s2 * r3)
      + (r0 * p1 + s0 * r1) * (p2 * q3 + q2 * s3) + (r0 * q1 + s0 * s1) * (r2 * q3 + s2 * s3))
    + ((p0 * p3 + q0 * r3) * (p2 * p1 + q2 * r1) + (p0 * q3 + q0 * s3) * (r2 * p1 + s2 * r1)
      + (r0 * p3 + s0 * r3) * (p2 * q1 + q2 * s1) + (r0 * q3 + s0 * s3) * (r2 * q1 + s2 * s1)) := by
  subst_vars; ring

lemma spin_fin (W0 B0 z0 W1 B1 z1 W2 B2 z2 W3 B3 z3 : ℂ) :
    4 * (((1+z0)/2 * ((1+z1)/2) + W0/2 * (B1/2) + B0/2 * (W1/2) + (1-z0)/2 * ((1-z1)/2)) * ((1+z2)/2 * ((1+z3)/2) + W2/2 * (B3/2) + B2/2 * (W3/2) + (1-z2)/2 * ((1-z3)/2))
    + ((1+z0)/2 * ((1+z3)/2) + W0/2 * (B3/2) + B0/2 * (W3/2) + (1-z0)/2 * ((1-z3)/2)) * ((1+z2)/2 * ((1+z1)/2) + W2/2 * (B1/2) + B2/2 * (W1/2) + (1-z2)/2 * ((1-z1)/2))
    + (((1+z0)/2 * ((1+z1)/2) + B0/2 * (W1/2)) * ((1+z2)/2 * ((1+z3)/2) + B2/2 * (W3/2)) + ((1+z0)/2 * (B1/2) + B0/2 * ((1-z1)/2)) * (W2/2 * ((1+z3)/2) + (1-z2)/2 * (W3/2))
      + (W0/2 * ((1+z1)/2) + (1-z0)/2 * (W1/2)) * ((1+z2)/2 * (B3/2) + B2/2 * ((1-z3)/2)) + (W0/2 * (B1/2) + (1-z0)/2 * ((1-z1)/2)) * (W2/2 * (B3/2) + (1-z2)/2 * ((1-z3)/2)))
    + (((1+z0)/2 * ((1+z3)/2) + B0/2 * (W3/2)) * ((1+z2)/2 * ((1+z1)/2) + B2/2 * (W1/2)) + ((1+z0)/2 * (B3/2) + B0/2 * ((1-z3)/2)) * (W2/2 * ((1+z1)/2) + (1-z2)/2 * (W1/2))
      + (W0/2 * ((1+z3)/2) + (1-z0)/2 * (W3/2)) * ((1+z2)/2 * (B1/2) + B2/2 * ((1-z1)/2)) + (W0/2 * (B3/2) + (1-z0)/2 * ((1-z3)/2)) * (W2/2 * (B1/2) + (1-z2)/2 * ((1-z1)/2))))
    = 2 * (1 + ((W0*B1+B0*W1)/2 + z0*z1)) * (1 + ((W2*B3+B2*W3)/2 + z2*z3)) + 2 * (1 + ((W0*B3+B0*W3)/2 + z0*z3)) * (1 + ((W1*B2+B1*W2)/2 + z1*z2))
      - (1 - ((W0*B2+B0*W2)/2 + z0*z2)) * (1 - ((W1*B3+B1*W3)/2 + z1*z3)) := by
  ring

lemma wb (a b c d : ℝ) : (((a:ℂ) + b * Complex.I) * (c - d * Complex.I) + ((a:ℂ) - b * Complex.I) * (c + d * Complex.I)) / 2 = ((a * c + b * d : ℝ) : ℂ) := by
  push_cast
  linear_combination (-(b:ℂ) * d) * Complex.I_sq

lemma real_part (p q r f : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hpt : r ≤ p + q)
    (hf : 4 * f = 2 * p ^ 2 + 2 * q ^ 2 - r ^ 2) :
    0 ≤ f ∧ (f = 0 ↔ p = q ∧ r = 2 * p) := by
  have h1 : r ^ 2 ≤ (p + q) ^ 2 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg (p - q)], ?_, ?_⟩
  · intro h0
    have hpq : p = q := by nlinarith [sq_nonneg (p - q)]
    subst hpq
    refine ⟨rfl, ?_⟩
    nlinarith
  · rintro ⟨rfl, rfl⟩
    nlinarith

lemma inn (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma inC (x y : EuclideanSpace ℂ (Fin 2)) : ⟪x, y⟫_ℂ = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma cc (x y : EuclideanSpace ℝ (Fin 3)) : ((⟪x, y⟫_ℝ : ℝ) : ℂ) =
    (((x 0 : ℂ) + x 1 * Complex.I) * (y 0 - y 1 * Complex.I) + ((x 0 : ℂ) - x 1 * Complex.I) * (y 0 + y 1 * Complex.I)) / 2 + x 2 * y 2 := by
  rw [inn, wb]; push_cast; ring

lemma nadd (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x + y‖ ^ 2 = 2 * (1 + ⟪x, y⟫_ℝ) := by
  rw [norm_add_sq_real, hx, hy]; ring

lemma nsub (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by
  rw [norm_sub_sq_real, hx, hy]; ring

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := by
  intro v hv f hf
  refine ⟨?_, ?_⟩
  · intro ψ hψ
    have e : ∀ a, ψ a 0 * conj (ψ a 0) = (1 + v a 2) / 2 ∧ ψ a 0 * conj (ψ a 1) = (v a 0 - v a 1 * Complex.I) / 2
        ∧ ψ a 1 * conj (ψ a 0) = (v a 0 + v a 1 * Complex.I) / 2 ∧ ψ a 1 * conj (ψ a 1) = (1 - v a 2) / 2 := by
      intro a
      have h := hψ a
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      have h11 := congrFun (congrFun h 1) 1
      simp at h00 h01 h10 h11
      refine ⟨by linear_combination h00, by linear_combination h01, by linear_combination h10, by linear_combination h11⟩
    have key := spin_key (ψ 0 0) (conj (ψ 0 0)) (ψ 0 1) (conj (ψ 0 1)) (ψ 1 0) (conj (ψ 1 0)) (ψ 1 1) (conj (ψ 1 1))
      (ψ 2 0) (conj (ψ 2 0)) (ψ 2 1) (conj (ψ 2 1)) (ψ 3 0) (conj (ψ 3 0)) (ψ 3 1) (conj (ψ 3 1))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (e 0).1 (e 0).2.1 (e 0).2.2.1 (e 0).2.2.2 (e 1).1 (e 1).2.1 (e 1).2.2.1 (e 1).2.2.2
      (e 2).1 (e 2).2.1 (e 2).2.2.1 (e 2).2.2.2 (e 3).1 (e 3).2.1 (e 3).2.2.1 (e 3).2.2.2
    have fin := spin_fin (v 0 0 + v 0 1 * Complex.I) (v 0 0 - v 0 1 * Complex.I) (v 0 2)
      (v 1 0 + v 1 1 * Complex.I) (v 1 0 - v 1 1 * Complex.I) (v 1 2)
      (v 2 0 + v 2 1 * Complex.I) (v 2 0 - v 2 1 * Complex.I) (v 2 2)
      (v 3 0 + v 3 1 * Complex.I) (v 3 0 - v 3 1 * Complex.I) (v 3 2)
    apply Complex.ofReal_injective
    have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
      intro z; rw [Complex.mul_conj, Complex.sq_norm]
    rw [Complex.ofReal_mul, hn, hf]
    push_cast
    rw [cc, cc, cc, cc, cc, cc, ← fin, ← key]
    simp only [inC, map_add, map_mul, Complex.conj_conj]
  · have h01 := nadd _ _ (hv 0) (hv 1)
    have h23 := nadd _ _ (hv 2) (hv 3)
    have h03 := nadd _ _ (hv 0) (hv 3)
    have h12 := nadd _ _ (hv 1) (hv 2)
    have h02 := nsub _ _ (hv 0) (hv 2)
    have h13 := nsub _ _ (hv 1) (hv 3)
    have pt := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (v 0) (-v 1) (v 2) (-v 3)
    have n1 : dist (v 0) (-v 1) = ‖v 0 + v 1‖ := by rw [dist_eq_norm]; congr 1; abel
    have n2 : dist (v 2) (-v 3) = ‖v 2 + v 3‖ := by rw [dist_eq_norm]; congr 1; abel
    have n3 : dist (-v 1) (v 2) = ‖v 1 + v 2‖ := by rw [dist_eq_norm, ← norm_neg]; congr 1; abel
    have n4 : dist (v 0) (-v 3) = ‖v 0 + v 3‖ := by rw [dist_eq_norm]; congr 1; abel
    have n5 : dist (-v 1) (-v 3) = ‖v 1 - v 3‖ := by rw [dist_eq_norm, ← norm_neg]; congr 1; abel
    rw [n1, n2, n3, n4, n5, dist_eq_norm] at pt
    have := real_part (‖v 0 + v 1‖ * ‖v 2 + v 3‖) (‖v 0 + v 3‖ * ‖v 1 + v 2‖) (‖v 0 - v 2‖ * ‖v 1 - v 3‖) f
      (by positivity) (by positivity) (by positivity) (by linarith)
      (by rw [mul_pow, mul_pow, mul_pow, h01, h23, h03, h12, h02, h13, hf]; ring)
    exact this
