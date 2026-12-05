import OMAStatements.S_arxiv_2109_12019

-- Problem: Global renormalised solutions and equilibration of reaction-diffusion systems with non-linear diffusion
-- Upstream: formal-conjectures statements/arxiv-2109.12019.lean:0 (declaration OMA.S_arxiv_2109_12019.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory in
theorem son16_A (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ t * Real.log t := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  · have := Real.one_sub_inv_le_log_of_pos h
    have h2 : t * (1 - t⁻¹) ≤ t * Real.log t := mul_le_mul_of_nonneg_left this ht
    have h3 : t * (1 - t⁻¹) = t - 1 := by field_simp
    linarith

theorem son16_B (t : ℝ) (ht : 0 ≤ t) : 3 * t - 2 * (t * Real.log t) ≤ 4 := by
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  · set s := Real.sqrt t with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr h
    have hss : s * s = t := Real.mul_self_sqrt ht
    have hl : Real.log t = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have h1 := Real.one_sub_inv_le_log_of_pos hs0
    have h2 : t * Real.log t ≥ 2 * s * s - 2 * s := by
      rw [hl]
      have : s * s * (1 - s⁻¹) ≤ s * s * Real.log s := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : s * s * (1 - s⁻¹) = s * s - s := by field_simp
      rw [← hss]; nlinarith
    rw [← hss]; rw [← hss] at h2
    nlinarith [sq_nonneg (s - 2)]

theorem son16_pt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ OMA.S_arxiv_2109_12019.entropyDensity x y ∧
    x ≤ 2 * OMA.S_arxiv_2109_12019.entropyDensity x y + 2 * y := by
  unfold OMA.S_arxiv_2109_12019.entropyDensity
  have ht : 0 ≤ x / y := div_nonneg hx hy.le
  have hxy : x = (x / y) * y := by field_simp
  have key : x * Real.log (x / y) - x + y = y * ((x/y) * Real.log (x/y) - x/y + 1) := by
    field_simp
  have A := son16_A _ ht
  have B := son16_B _ ht
  set t := x / y
  rw [key]
  constructor
  · nlinarith
  · have : x = t * y := hxy
    nlinarith

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019.main := by
  intro X _ μ _ I _ u uInf hm hnn hpos hint i
  have hh : ∀ j, ∀ᵐ x ∂μ, 0 ≤ OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) := by
    intro j; filter_upwards [hnn j] with x hx
    exact (son16_pt _ _ hx (hpos j)).1
  constructor
  · apply integral_congr_ae
    filter_upwards [hnn i] with x hx
    exact Real.norm_of_nonneg hx
  · have hb : ∀ᵐ x ∂μ, u i x ≤ 2 * OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + 2 * uInf i := by
      filter_upwards [hnn i] with x hx
      exact (son16_pt _ _ hx (hpos i)).2
    have hI : Integrable (fun x => 2 * OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + 2 * uInf i) μ :=
      ((hint i).const_mul 2).add (integrable_const _)
    have hui : Integrable (u i) μ := by
      refine Integrable.mono' hI (hm i).aestronglyMeasurable ?_
      filter_upwards [hnn i, hb] with x hx hb
      rw [Real.norm_of_nonneg hx]; exact hb
    have h1 : ∫ x, u i x ∂μ ≤ ∫ x, (2 * OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) + 2 * uInf i) ∂μ :=
      integral_mono_ae hui hI hb
    rw [integral_add ((hint i).const_mul 2) (integrable_const _), integral_const_mul] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 : ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u i x) (uInf i) ∂μ ≤
        ∑ j, ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) ∂μ :=
      Finset.single_le_sum (f := fun j => ∫ x, OMA.S_arxiv_2109_12019.entropyDensity (u j x) (uInf j) ∂μ)
        (fun j _ => integral_nonneg_of_ae (hh j)) (Finset.mem_univ i)
    have h3 : uInf i ≤ ∑ j, uInf j :=
      Finset.single_le_sum (f := fun j => uInf j) (fun j _ => (hpos j).le) (Finset.mem_univ i)
    linarith
