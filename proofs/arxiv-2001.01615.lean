import OMAStatements.S_arxiv_2001_01615

open Filter Topology OMA.S_arxiv_2001_01615

namespace Son70d

lemma sin_ne_zero_ev : ∀ᶠ x : ℝ in 𝓝[≠] 0, Real.sin x ≠ 0 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Set.Ioo (-Real.pi) Real.pi :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with x hx hx0
  intro h
  rcases Real.sin_eq_zero_iff_of_lt_of_lt hx.1 hx.2 |>.mp h |> fun h => h
  exact hx0 rfl

lemma cos_ne_zero_ev : ∀ᶠ x : ℝ in 𝓝 0, Real.cos x ≠ 0 := by
  have : Tendsto Real.cos (𝓝 0) (𝓝 1) := by
    simpa using Real.continuous_cos.tendsto 0
  exact this.eventually_ne one_ne_zero |> fun h => h.mono fun x hx => hx |> fun h => by
    exact fun hc => by simp_all

lemma limA : Tendsto (fun x : ℝ => (x - Real.sin x * Real.cos x) / (Real.sin x) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hf : ∀ᶠ x : ℝ in 𝓝[≠] 0, HasDerivAt (fun x : ℝ => x - Real.sin x * Real.cos x) (2 * Real.sin x ^ 2) x := by
    refine Eventually.of_forall fun x => ?_
    have := ((hasDerivAt_id' x).sub ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)))
    refine this.congr_deriv ?_
    have := Real.sin_sq_add_cos_sq x
    nlinarith
  have hg : ∀ᶠ x : ℝ in 𝓝[≠] 0, HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin x * Real.cos x) x := by
    refine Eventually.of_forall fun x => ?_
    have := (Real.hasDerivAt_sin x).pow 2
    refine this.congr_deriv ?_
    simp
  have hg' : ∀ᶠ x : ℝ in 𝓝[≠] 0, 2 * Real.sin x * Real.cos x ≠ 0 := by
    filter_upwards [sin_ne_zero_ev, eventually_nhdsWithin_of_eventually_nhds cos_ne_zero_ev] with x h1 h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero h1) h2
  have hfa : Tendsto (fun x : ℝ => x - Real.sin x * Real.cos x) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => x - Real.sin x * Real.cos x) := by fun_prop
    have h := this.tendsto 0
    simp at h
    exact h.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ => Real.sin x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => Real.sin x ^ 2) := by fun_prop
    have h := this.tendsto 0
    simp at h
    exact h.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun x : ℝ => (2 * Real.sin x ^ 2) / (2 * Real.sin x * Real.cos x)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.sin x / Real.cos x) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun x : ℝ => Real.sin x / Real.cos x) 0 :=
        Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt (by simp)
      simpa using this.tendsto
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [sin_ne_zero_ev] with x hx
    by_cases hc : Real.cos x = 0
    · simp [hc]
    · field_simp
  exact HasDerivAt.lhopital_zero_nhdsNE hf hg hg' hfa hga hdiv

lemma limB : Tendsto (fun x : ℝ => x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
  have hf : ∀ᶠ x : ℝ in 𝓝[≠] 0, HasDerivAt (fun x : ℝ => x) 1 x :=
    Eventually.of_forall fun x => hasDerivAt_id x
  have hg : ∀ᶠ x : ℝ in 𝓝[≠] 0, HasDerivAt Real.sin (Real.cos x) x :=
    Eventually.of_forall fun x => Real.hasDerivAt_sin x
  have hg' : ∀ᶠ x : ℝ in 𝓝[≠] 0, Real.cos x ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds cos_ne_zero_ev
  have hfa : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hga : Tendsto Real.sin (𝓝[≠] 0) (𝓝 0) := by
    have h := Real.continuous_sin.tendsto 0
    simp at h
    exact h.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun x : ℝ => (1:ℝ) / Real.cos x) (𝓝[≠] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ => (1:ℝ) / Real.cos x) 0 :=
      continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  exact HasDerivAt.lhopital_zero_nhdsNE hf hg hg' hfa hga hdiv

lemma half_tendsto : Tendsto (fun θ : ℝ => θ / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun θ : ℝ => θ / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    simpa using hθ

end Son70d

open Son70d in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set L : ℝ := (q - p) ^ 2 + (topEdge a ε p) ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hs : (√L) ^ 2 = L := Real.sq_sqrt hL0
  have hsin : ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.sin (θ / 2) ≠ 0 := half_tendsto.eventually sin_ne_zero_ev
  constructor
  · have h1 := (limA.comp half_tendsto).const_mul (L / 4)
    simp only [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hsin] with θ hθ
    simp only [Function.comp, radius]
    rw [Real.cot_eq_cos_div_sin, div_pow, mul_pow, hs]
    field_simp
    ring
  · have h1 := (limB.comp half_tendsto).const_mul (√L)
    simp only [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hsin] with θ hθ
    simp only [Function.comp, radius]
    field_simp
    rw [hL]; ring
