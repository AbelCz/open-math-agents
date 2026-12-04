import OMAStatements.S_arxiv_2111_02285

namespace OMA.Fab

open OMA.S_arxiv_2111_02285 Filter Set
open scoped Topology

lemma bound2 (lam R : ℝ) (hR : 0 < R) (hl : 2 * R ≤ lam) (s : ℂ) (hs : ‖s‖ < R) :
    ‖(lam : ℂ) / (s + (lam : ℂ))‖ ≤ 2 := by
  have h0 : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 : ‖(lam : ℂ)‖ ≤ ‖s + (lam : ℂ)‖ + ‖s‖ := by
    have := norm_sub_le (s + (lam : ℂ)) s
    rwa [add_sub_cancel_left] at this
  have h2 : 0 < ‖s + (lam : ℂ)‖ := by linarith
  rw [norm_div, div_le_iff₀ h2, h0]
  linarith

lemma bound1 (lam : ℝ) (hl : 0 < lam) (s : ℂ) (hs : 0 < s.re) :
    ‖(lam : ℂ) / (s + (lam : ℂ))‖ ≤ 1 := by
  have h0 : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have h1 : lam ≤ ‖s + (lam : ℂ)‖ := by
    have := Complex.re_le_norm (s + (lam : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at this
    linarith
  rw [norm_div, div_le_iff₀ (by linarith), h0]
  linarith

lemma open_poleFree (eigenvalue : ℕ → ℝ) (hpos : ∀ n, 0 < eigenvalue n)
    (ht : Tendsto eigenvalue atTop atTop) : IsOpen (poleFree eigenvalue) := by
  rw [isOpen_iff_mem_nhds]
  intro s0 hs0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop (‖s0‖ + 1))
  have hfin : IsClosed ((fun n => -(eigenvalue n : ℂ)) '' {n | n < N}) :=
    ((Set.finite_lt_nat N).image _).isClosed
  have hmem : ((fun n => -(eigenvalue n : ℂ)) '' {n | n < N})ᶜ ∩ Metric.ball s0 1 ∈ 𝓝 s0 := by
    refine Filter.inter_mem (hfin.isOpen_compl.mem_nhds ?_) (Metric.ball_mem_nhds s0 one_pos)
    rintro ⟨n, -, hn⟩
    exact hs0 ⟨n, hn⟩
  refine Filter.mem_of_superset hmem ?_
  rintro s ⟨h1, h2⟩ ⟨n, hn⟩
  by_cases hnN : n < N
  · exact h1 ⟨n, hnN, hn⟩
  · have hlam := hN n (not_lt.mp hnN)
    have hs : ‖s‖ = eigenvalue n := by
      rw [← hn, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos n)]
    have h3 : ‖s‖ ≤ ‖s - s0‖ + ‖s0‖ := by
      have := norm_add_le (s - s0) s0
      rwa [sub_add_cancel] at this
    rw [Metric.mem_ball, dist_eq_norm] at h2
    linarith

lemma part1 (eigenvalue : ℕ → ℝ) (a : ℕ → ℝ)
    (ht : Tendsto eigenvalue atTop atTop) (hsum : Summable (fun n => ‖a n‖))
    (R : ℝ) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun N s => ∑ n ∈ Finset.range N, (a n : ℂ) * ((eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))))
      (fun s => ∑' n, (a n : ℂ) * ((eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ)))) atTop
      (Metric.ball 0 R ∩ poleFree eigenvalue) := by
  refine tendstoUniformlyOn_tsum_nat_eventually (u := fun n => 2 * ‖a n‖) (hsum.mul_left 2) ?_
  refine (ht.eventually_ge_atTop (2 * R)).mono fun n hn s hs => ?_
  have hsR : ‖s‖ < R := by simpa using hs.1
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right (bound2 _ R hR hn s hsR) (norm_nonneg _)

lemma part2 (eigenvalue : ℕ → ℝ) (a : ℕ → ℝ) (hpos : ∀ n, 0 < eigenvalue n)
    (ht : Tendsto eigenvalue atTop atTop) (hsum : Summable (fun n => ‖a n‖)) :
    DifferentiableOn ℂ
      (fun s => ∑' n, (a n : ℂ) * ((eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))))
      (poleFree eigenvalue) := by
  have hc : TendstoLocallyUniformlyOn
      (fun N s => ∑ n ∈ Finset.range N, (a n : ℂ) * ((eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))))
      (fun s => ∑' n, (a n : ℂ) * ((eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ)))) atTop
      (poleFree eigenvalue) := by
    intro u hu x hx
    have hR : (0 : ℝ) < ‖x‖ + 1 := by positivity
    refine ⟨Metric.ball 0 (‖x‖ + 1) ∩ poleFree eigenvalue, ?_,
      part1 eigenvalue a ht hsum (‖x‖ + 1) hR u hu⟩
    refine Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds ?_))
      self_mem_nhdsWithin
    simp
  refine hc.differentiableOn (Eventually.of_forall fun N => ?_) (open_poleFree eigenvalue hpos ht)
  refine DifferentiableOn.fun_sum fun n _ => ?_
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.div (differentiableAt_const _) (differentiableAt_id.add_const _)
  intro h0
  exact hs ⟨n, by simp only; linear_combination -h0⟩

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ eigenvalue a left right hpos ht hlr hsum hsumk
  have P2 : ∀ k, DifferentiableOn ℂ
      (fun s => ∑' n, OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n s)
      (OMA.S_arxiv_2111_02285.poleFree eigenvalue) :=
    fun k => OMA.Fab.part2 eigenvalue (a k) hpos ht (hsum k)
  refine ⟨fun k R hR => OMA.Fab.part1 eigenvalue (a k) ht (hsum k) R hR, P2, ?_⟩
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {s : ℂ | 0 < s.re} ⊆ OMA.S_arxiv_2111_02285.poleFree eigenvalue := by
    rintro s hs ⟨n, hn⟩
    have h1 : s.re = -eigenvalue n := by rw [← hn]; simp
    have h2 : 0 < s.re := hs
    linarith [hpos n]
  refine DifferentiableOn.analyticOnNhd ?_ hU
  refine Complex.differentiableOn_tsum_of_summable_norm (u := fun k => 2 * ∑' n, ‖a k n‖)
    (hsumk.mul_left 2) (fun k => ?_) hU (fun k w hw => ?_)
  · refine DifferentiableOn.mul ?_ ((P2 k).mono hsub)
    apply Differentiable.differentiableOn
    fun_prop
  · have hw' : 0 < w.re := hw
    have e1 : ∀ c : ℝ, 0 ≤ c → ‖Complex.exp (-(c : ℂ) * w)‖ ≤ 1 := by
      intro c hc
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have : (-(c : ℂ) * w).re = -c * w.re := by simp
      rw [this]
      nlinarith
    have h1 : ‖Complex.exp (-(left k : ℂ) * w) - Complex.exp (-(right k : ℂ) * w)‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      linarith [e1 _ (hlr k).1, e1 _ (hlr k).2]
    have h2 : ‖∑' n, OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n w‖ ≤ ∑' n, ‖a k n‖ := by
      refine tsum_of_norm_bounded (hsum k).hasSum fun n => ?_
      unfold OMA.S_arxiv_2111_02285.spectralTerm
      rw [norm_mul, Complex.norm_real]
      have := OMA.Fab.bound1 (eigenvalue n) (hpos n) w hw'
      nlinarith [norm_nonneg (a k n)]
    rw [norm_mul]
    have h3 : 0 ≤ ∑' n, ‖a k n‖ := tsum_nonneg fun n => norm_nonneg _
    nlinarith [norm_nonneg (Complex.exp (-(left k : ℂ) * w) - Complex.exp (-(right k : ℂ) * w)),
      norm_nonneg (∑' n, OMA.S_arxiv_2111_02285.spectralTerm eigenvalue a k n w)]
