import OMAStatements.S_arxiv_2203_10687

namespace Fab4AG
open InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem nrm (x x' : E) (r : ℝ) (hr : 0 < r) (hx : r ≤ ‖x‖) (hx' : r ≤ ‖x'‖) :
    ‖(‖x‖⁻¹ • x) - (‖x'‖⁻¹ • x')‖ ≤ 2 / r * ‖x - x'‖ := by
  have ha : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hb : 0 < ‖x'‖ := lt_of_lt_of_le hr hx'
  have e : ‖x‖⁻¹ • x - ‖x'‖⁻¹ • x' = ‖x‖⁻¹ • (x - x') + (‖x‖⁻¹ - ‖x'‖⁻¹) • x' := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have h1 : ‖x‖⁻¹ - ‖x'‖⁻¹ = (‖x'‖ - ‖x‖) / (‖x‖ * ‖x'‖) := by field_simp
  have h2 : |‖x‖⁻¹ - ‖x'‖⁻¹| * ‖x'‖ = |‖x'‖ - ‖x‖| / ‖x‖ := by
    rw [h1, abs_div, abs_of_pos (mul_pos ha hb)]
    field_simp
  rw [h2]
  have h3 : |‖x'‖ - ‖x‖| ≤ ‖x - x'‖ := by
    rw [norm_sub_rev x x']
    exact abs_norm_sub_norm_le x' x
  have h4 : |‖x'‖ - ‖x‖| / ‖x‖ ≤ ‖x - x'‖ / r :=
    div_le_div₀ (norm_nonneg _) h3 hr hx
  have h5 : ‖x‖⁻¹ * ‖x - x'‖ ≤ ‖x - x'‖ / r := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr hx
  have h6 : 2 / r * ‖x - x'‖ = ‖x - x'‖ / r + ‖x - x'‖ / r := by ring
  linarith

theorem unit (x : E) (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']

theorem cos_eq (x y : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    Real.cos (angle x y) = inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) := by
  rw [cos_angle, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem cosdiff (x y x' y' : E) (r : ℝ) (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖)
    (hx' : r ≤ ‖x'‖) (hy' : r ≤ ‖y'‖) :
    |Real.cos (angle x y) - Real.cos (angle x' y')| ≤ 2 / r * (‖x - x'‖ + ‖y - y'‖) := by
  have ha : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hb : 0 < ‖x'‖ := lt_of_lt_of_le hr hx'
  have hc : 0 < ‖y‖ := lt_of_lt_of_le hr hy
  have hd : 0 < ‖y'‖ := lt_of_lt_of_le hr hy'
  rw [cos_eq x y ha hc, cos_eq x' y' hb hd]
  have e : inner ℝ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) - inner ℝ (‖x'‖⁻¹ • x') (‖y'‖⁻¹ • y') =
      inner ℝ (‖x‖⁻¹ • x - ‖x'‖⁻¹ • x') (‖y‖⁻¹ • y) +
      inner ℝ (‖x'‖⁻¹ • x') (‖y‖⁻¹ • y - ‖y'‖⁻¹ • y') := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_real_inner_le_norm (‖x‖⁻¹ • x - ‖x'‖⁻¹ • x') (‖y‖⁻¹ • y)
  have h2 := abs_real_inner_le_norm (‖x'‖⁻¹ • x') (‖y‖⁻¹ • y - ‖y'‖⁻¹ • y')
  rw [unit y hc, mul_one] at h1
  rw [unit x' hb, one_mul] at h2
  have h3 := nrm x x' r hr hx hx'
  have h4 := nrm y y' r hr hy hy'
  rw [mul_add]
  linarith

end Fab4AG

open Fab4AG InnerProductGeometry OMA.S_arxiv_2203_10687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  have hC : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
        Real.cos (angle p.1 p.2)) (angleDomain m r) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε * r / 8, by positivity, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ hd
    simp only at hx hy hx' hy' ⊢
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd
    simp only at hd
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (cosdiff x y x' y' r hr hx hy hx' hy') ?_
    have h1 : 2 / r * (‖x - x'‖ + ‖y - y'‖) ≤ 2 / r * (ε * r / 8 + ε * r / 8) :=
      mul_le_mul_of_nonneg_left (by linarith [hd.1, hd.2]) (by positivity)
    have h2 : 2 / r * (ε * r / 8 + ε * r / 8) = ε / 2 := by field_simp; ring
    linarith
  refine ⟨hC, ?_⟩
  have hg : UniformContinuousOn (fun c : ℝ => Real.sqrt (1 - c ^ 2)) (Set.Icc (-1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (by fun_prop : Continuous fun c : ℝ => Real.sqrt (1 - c ^ 2)).continuousOn
  have e : (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      Real.sin (angle p.1 p.2)) =
      (fun c : ℝ => Real.sqrt (1 - c ^ 2)) ∘
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
          Real.cos (angle p.1 p.2)) := by
    funext p
    exact Real.sin_eq_sqrt_one_sub_cos_sq (angle_nonneg _ _) (angle_le_pi _ _)
  rw [e]
  exact hg.comp hC (fun p _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
