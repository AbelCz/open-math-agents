import OMAStatements.S_arxiv_2602_18215
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf' hf''
  -- generic integration step
  have step : ∀ (g g' : ℝ → ℝ) (n : ℕ) (ε r : ℝ), (∀ x, HasDerivAt g (g' x) x) → g 0 = 0 →
      0 ≤ ε → (∀ x, |x| < r → |g' x| ≤ ε * |x| ^ n) → ∀ x, |x| < r → |g x| ≤ ε * |x| ^ (n + 1) := by
    intro g g' n ε r hg g0 hε hb x hx
    have hconv : Convex ℝ (Metric.closedBall (0 : ℝ) |x|) := convex_closedBall 0 |x|
    have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) |x| := by
      simp [Metric.mem_closedBall]
    have hxm : x ∈ Metric.closedBall (0 : ℝ) |x| := by
      simp [Metric.mem_closedBall]
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (C := ε * |x| ^ n) (s := Metric.closedBall (0 : ℝ) |x|)
      (fun y _ => (hg y).hasDerivWithinAt)
      (by
        intro y hy
        have hy' : |y| ≤ |x| := by simpa [Metric.mem_closedBall] using hy
        rw [Real.norm_eq_abs]
        refine (hb y (lt_of_le_of_lt hy' hx)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy' n) hε)
      hconv h0 hxm
    rw [g0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [pow_succ, ← mul_assoc]
    exact this
  have dh : ∀ x, HasDerivAt
      (fun y => f y - f 0 - deriv f 0 * y - deriv (deriv f) 0 * y ^ 2 / 2 -
        deriv (deriv (deriv f)) 0 * y ^ 3 / 6)
      (deriv f x - deriv f 0 - deriv (deriv f) 0 * x - deriv (deriv (deriv f)) 0 * x ^ 2 / 2) x := by
    intro x
    have p1 := (hf x).hasDerivAt
    have p2 := (hasDerivAt_id' x).const_mul (deriv f 0)
    have p3 := ((hasDerivAt_pow 2 x).const_mul (deriv (deriv f) 0)).div_const 2
    have p4 := ((hasDerivAt_pow 3 x).const_mul (deriv (deriv (deriv f)) 0)).div_const 6
    refine ((((p1.sub_const (f 0)).sub p2).sub p3).sub p4).congr_deriv ?_
    norm_num
    ring
  have dh1 : ∀ x, HasDerivAt
      (fun y => deriv f y - deriv f 0 - deriv (deriv f) 0 * y - deriv (deriv (deriv f)) 0 * y ^ 2 / 2)
      (deriv (deriv f) x - deriv (deriv f) 0 - deriv (deriv (deriv f)) 0 * x) x := by
    intro x
    have p1 := (hf' x).hasDerivAt
    have p2 := (hasDerivAt_id' x).const_mul (deriv (deriv f) 0)
    have p3 := ((hasDerivAt_pow 2 x).const_mul (deriv (deriv (deriv f)) 0)).div_const 2
    refine (((p1.sub_const (deriv f 0)).sub p2).sub p3).congr_deriv ?_
    norm_num
    ring
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hf'' 0).hasDerivAt)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε6 : 0 < ε / 6 := by positivity
  have hev := hlo.def hε6
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have H2 : ∀ x, |x| < r → |deriv (deriv f) x - deriv (deriv f) 0 - deriv (deriv (deriv f)) 0 * x| ≤
      ε / 6 * |x| ^ 1 := by
    intro x hx
    have := hball (y := x) (by simpa [Real.dist_eq] using hx)
    simpa [zero_add, smul_eq_mul, Real.norm_eq_abs, mul_comm] using this
  have H1 := step _ _ 1 (ε / 6) r dh1 (by simp) hε6.le H2
  have H0 := step _ _ 2 (ε / 6) r dh (by simp) hε6.le H1
  refine ⟨r, hr, ?_⟩
  intro δ hδ hdist
  have hδ0 : δ ≠ 0 := hδ
  have hlt : |δ| < r := by simpa [Real.dist_eq] using hdist
  have hpos : 0 < |δ| := abs_pos.2 hδ0
  have b2 := H2 δ hlt
  have b1 := H1 δ hlt
  have b0 := H0 δ hlt
  have c2 : |(deriv (deriv f) δ - deriv (deriv f) 0 - deriv (deriv (deriv f)) 0 * δ) / δ| ≤ ε / 6 := by
    rw [abs_div, div_le_iff₀ hpos]
    simpa using b2
  have c1 : |(deriv f δ - deriv f 0 - deriv (deriv f) 0 * δ - deriv (deriv (deriv f)) 0 * δ ^ 2 / 2) /
      δ ^ 2| ≤ ε / 6 := by
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hpos 2)]
    exact b1
  have c0 : |(f δ - f 0 - deriv f 0 * δ - deriv (deriv f) 0 * δ ^ 2 / 2 -
      deriv (deriv (deriv f)) 0 * δ ^ 3 / 6) / δ ^ 3| ≤ ε / 6 := by
    rw [abs_div, abs_pow, div_le_iff₀ (pow_pos hpos 3)]
    exact b0
  have key : (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ -
      deriv (deriv (deriv f)) 0 / 3 =
      (deriv (deriv f) δ - deriv (deriv f) 0 - deriv (deriv (deriv f)) 0 * δ) / δ -
      2 * ((deriv f δ - deriv f 0 - deriv (deriv f) 0 * δ - deriv (deriv (deriv f)) 0 * δ ^ 2 / 2) /
      δ ^ 2) +
      2 * ((f δ - f 0 - deriv f 0 * δ - deriv (deriv f) 0 * δ ^ 2 / 2 -
      deriv (deriv (deriv f)) 0 * δ ^ 3 / 6) / δ ^ 3) := by
    field_simp
    ring
  rw [Real.dist_eq, key]
  have t1 := abs_add_le
    ((deriv (deriv f) δ - deriv (deriv f) 0 - deriv (deriv (deriv f)) 0 * δ) / δ -
      2 * ((deriv f δ - deriv f 0 - deriv (deriv f) 0 * δ - deriv (deriv (deriv f)) 0 * δ ^ 2 / 2) /
      δ ^ 2))
    (2 * ((f δ - f 0 - deriv f 0 * δ - deriv (deriv f) 0 * δ ^ 2 / 2 -
      deriv (deriv (deriv f)) 0 * δ ^ 3 / 6) / δ ^ 3))
  have t2 := abs_sub
    ((deriv (deriv f) δ - deriv (deriv f) 0 - deriv (deriv (deriv f)) 0 * δ) / δ)
    (2 * ((deriv f δ - deriv f 0 - deriv (deriv f) 0 * δ - deriv (deriv (deriv f)) 0 * δ ^ 2 / 2) /
      δ ^ 2))
  rw [abs_mul, abs_two] at t1 t2
  linarith
