import OMAStatements.S_mo_196114

open OMA.S_mo_196114 Filter Topology

noncomputable def Lg (p : C4) : C4 →L[ℂ] ℂ :=
  (2 * p 0) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0
  + (4 * p 1 ^ 3) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1
  + (4 * p 2 ^ 3) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2
  + (3 * p 3 ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3

lemma hg_deriv (p : C4) : HasFDerivAt g (Lg p) p := by
  have h0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).hasFDerivAt (x := p)
  have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2).hasFDerivAt (x := p)
  have h3 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3).hasFDerivAt (x := p)
  have := (((h0.pow 2).add (h1.pow 4)).add (h2.pow 4)).add (h3.pow 3)
  refine HasFDerivAt.congr_fderiv this ?_
  ext v
  simp [Lg]

lemma factor0 (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (h0 : u 0 = 0) :
    ∃ u1 : ℂ → ℂ, AnalyticAt ℂ u1 0 ∧ ∀ ζ, u ζ = ζ * u1 ζ := by
  obtain ⟨p, hp⟩ := hu
  refine ⟨dslope u 0, hp.has_fpower_series_dslope_fslope.analyticAt, fun ζ => ?_⟩
  have := sub_smul_dslope u 0 ζ
  simp only [sub_zero, smul_eq_mul, h0, sub_zero] at this
  exact this.symm

lemma no_section (x y z : ℂ → ℂ) (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hz : AnalyticAt ℂ z 0) (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (h : ∀ᶠ ζ in 𝓝 (0 : ℂ), x ζ ^ 2 + y ζ ^ 4 + z ζ ^ 4 + ζ ^ 3 = 0) : False := by
  obtain ⟨x1, hx1, ex⟩ := factor0 x hx hx0
  obtain ⟨y1, hy1, ey⟩ := factor0 y hy hy0
  obtain ⟨z1, hz1, ez⟩ := factor0 z hz hz0
  have hnz : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ≠ 0 := self_mem_nhdsWithin
  have hh : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), x ζ ^ 2 + y ζ ^ 4 + z ζ ^ 4 + ζ ^ 3 = 0 :=
    eventually_nhdsWithin_of_eventually_nhds h
  -- step A
  have hA : x1 0 = 0 := by
    let E : ℂ → ℂ := fun ζ => x1 ζ ^ 2 + ζ ^ 2 * y1 ζ ^ 4 + ζ ^ 2 * z1 ζ ^ 4 + ζ
    have hE : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), E ζ = 0 := by
      filter_upwards [hh, hnz] with ζ h1 h2
      rw [ex, ey, ez] at h1
      have : ζ ^ 2 * E ζ = 0 := by simp only [E]; linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 h2)
    have hc : ContinuousAt E 0 := by
      have a1 := hx1.continuousAt
      have a2 := hy1.continuousAt
      have a3 := hz1.continuousAt
      simp only [E]
      fun_prop
    have := tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds hE
    simp only [E] at this
    simpa using this
  obtain ⟨x2, hx2, ex2⟩ := factor0 x1 hx1 hA
  let F : ℂ → ℂ := fun ζ => ζ * x2 ζ ^ 2 + ζ * y1 ζ ^ 4 + ζ * z1 ζ ^ 4 + 1
  have hF : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), F ζ = 0 := by
    filter_upwards [hh, hnz] with ζ h1 h2
    rw [ex, ey, ez, ex2] at h1
    have : ζ ^ 3 * F ζ = 0 := by simp only [F]; linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 h2)
  have hc : ContinuousAt F 0 := by
    have a1 := hx2.continuousAt
    have a2 := hy1.continuousAt
    have a3 := hz1.continuousAt
    simp only [F]
    fun_prop
  have := tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds hF
  simp [F] at this

theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  have hfd : ∀ p : C4, fderiv ℂ g p = Lg p := fun p => (hg_deriv p).fderiv
  have hL0 : Lg 0 = 0 := by ext v; simp [Lg]
  refine ⟨by simp [g], by rw [hfd, hL0], ?_, ?_, ?_⟩
  · intro p _ hp
    rw [hfd] at hp
    have e0 := congrArg (fun L => L (Pi.single 0 1)) hp
    have e1 := congrArg (fun L => L (Pi.single 1 1)) hp
    have e2 := congrArg (fun L => L (Pi.single 2 1)) hp
    have e3 := congrArg (fun L => L (Pi.single 3 1)) hp
    simp [Lg] at e0 e1 e2 e3
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  · intro t
    refine ⟨Pi.single 3 t, ?_, by simp [h]⟩
    show fderiv ℂ g 0 _ = 0
    rw [hfd, hL0]; rfl
  · rintro ⟨f, hanal, h0, hev⟩
    have proj : ∀ i : Fin 4, AnalyticAt ℂ (fun ζ => f ζ i) 0 := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt (f 0)).comp hanal
    refine no_section (fun ζ => f ζ 0) (fun ζ => f ζ 1) (fun ζ => f ζ 2) (proj 0) (proj 1) (proj 2)
      (by simp [h0]) (by simp [h0]) (by simp [h0]) ?_
    filter_upwards [hev] with ζ hζ
    obtain ⟨h1, h2⟩ := hζ
    simp only [g, h] at h1 h2
    rw [h2] at h1
    exact h1
