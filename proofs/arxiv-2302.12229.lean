import OMAStatements.S_arxiv_2302_12229

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12229 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_12229.main := by
  intro Ω _ μ _ Y hfinite
  have h0 : complexMGF Y μ 0 = 1 := by simp [complexMGF]
  have hA0 : AnalyticAt ℂ (complexMGF Y μ) 0 := analyticAt_complexMGF (by simpa using hfinite)
  have hS : ∀ᶠ z : ℂ in nhds 0, z.re ∈ interior (integrableExpSet Y μ) := by
    have hopen : IsOpen {z : ℂ | z.re ∈ interior (integrableExpSet Y μ)} :=
      isOpen_interior.preimage Complex.continuous_re
    exact hopen.mem_nhds (by simpa using hfinite)
  have hslit : ∀ᶠ z : ℂ in nhds 0, complexMGF Y μ z ∈ Complex.slitPlane := by
    apply hA0.continuousAt.eventually
    rw [h0]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hS.and hslit)
  have hball' : ∀ z ∈ Metric.ball (0 : ℂ) ε, z.re ∈ interior (integrableExpSet Y μ) ∧
      complexMGF Y μ z ∈ Complex.slitPlane := fun z hz => hball (by simpa [dist_eq_norm] using hz)
  have han : AnalyticOnNhd ℂ (complexCGF Y μ) (Metric.ball 0 ε) := by
    intro z hz
    exact (analyticAt_complexMGF (hball' z hz).1).clog (hball' z hz).2
  refine ⟨ε, hε, han, ?_⟩
  intro z hz
  have hsum := Complex.hasSum_taylorSeries_on_ball han.differentiableOn hz
  have hc0 : complexCGF Y μ 0 = 0 := by
    unfold complexCGF
    rw [h0, Complex.log_one]
  have h1 := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    sub_zero, pow_zero, iteratedDeriv_zero, hc0, smul_eq_mul, mul_zero] at h1
  have e : (fun n : ℕ => (iteratedDeriv (n + 1) (complexCGF Y μ) 0 / ((n + 1).factorial : ℂ)) *
      z ^ (n + 1)) = (fun n : ℕ => ((n + 1).factorial : ℂ)⁻¹ *
        (z ^ (n + 1) * iteratedDeriv (n + 1) (complexCGF Y μ) 0)) := by
    funext n
    rw [div_eq_inv_mul]
    ring
  rw [e]
  exact h1
