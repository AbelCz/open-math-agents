import OMAStatements.S_mo_257538

-- Problem: Continuity (and possibly smoothness) of a multivariable powerseries with positive coefficients bounded on a curve
-- Upstream: formal-conjectures statements/mo-257538.lean:0 (declaration OMA.S_mo_257538.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open Set Filter
open scoped Topology ContDiff
open OMA.S_mo_257538 OMA.S_mo_257538.PowerCurve OMA.S_mo_257538.PowerSeriesEdge

lemma lsc_part (f : ℕ → (Icc (0:ℝ) 1) → ℝ) (hc : ∀ k, Continuous (f k))
    (hn : ∀ k x, 0 ≤ f k x) (hs : ∀ x, Summable fun k => f k x) :
    LowerSemicontinuous (fun x => ∑' k, f k x) := by
  intro x y hy
  have h1 : Filter.Tendsto (fun s : Finset ℕ => ∑ k ∈ s, f k x) Filter.atTop (nhds (∑' k, f k x)) :=
    (hs x).hasSum
  obtain ⟨s, hs'⟩ := (h1.eventually (lt_mem_nhds hy)).exists
  have h2 : Continuous (fun x' => ∑ k ∈ s, f k x') := continuous_finset_sum _ (fun k _ => hc k)
  have h3 : ∀ᶠ x' in nhds x, y < ∑ k ∈ s, f k x' := h2.continuousAt.eventually (lt_mem_nhds hs')
  filter_upwards [h3] with x' hx'
  exact lt_of_lt_of_le hx' ((hs x').sum_le_tsum s (fun k _ => hn k x'))


lemma eta_zero {t : ℝ} (h : t ≤ 1 / 4) : eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma eta_one {t : ℝ} (h : 1 / 2 ≤ t) : eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma eta_nonneg (t : ℝ) : 0 ≤ eta t := Real.smoothTransition.nonneg _
lemma eta_le_one (t : ℝ) : eta t ≤ 1 := Real.smoothTransition.le_one _

lemma geom_summable (x y : ℝ) (hy : |y| < 1) : Summable (fun k => |term x y k|) := by
  have : (fun k => |term x y k|) = fun k => (|x| * |y|) * |y| ^ k := by
    funext k; simp [term, abs_mul, abs_pow, pow_succ]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left _

lemma value_eq (x y : ℝ) (hy : |y| < 1) : value x y = x * y / (1 - y) := by
  have h1 : (fun k => term x y k) = fun k => (x * y) * y ^ k := by
    funext k; simp [term, pow_succ]; ring
  unfold value
  rw [h1, tsum_mul_left, tsum_geometric_of_abs_lt_one hy]
  field_simp

lemma gamma_snd_le (t : ℝ) (ht : 0 ≤ t) : (gamma t).2 ≤ t := by
  simp only [gamma]
  nlinarith [eta_nonneg t, eta_le_one t]

lemma gamma_snd_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (gamma t).2 := by
  simp only [gamma]
  exact mul_nonneg ht (eta_nonneg t)

lemma gamma_abs_lt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : |(gamma t).2| < 1 := by
  rw [abs_of_nonneg (gamma_snd_nonneg t ht0)]
  linarith [gamma_snd_le t ht0]

lemma along_eq (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    along t = (1 - t) * (t * eta t) / (1 - t * eta t) := by
  unfold along
  rw [value_eq _ _ (gamma_abs_lt t ht0 ht1)]
  rfl

lemma along_one : along 1 = 0 := by
  simp [along, gamma, value, term]

theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  have hcd : ContDiff ℝ ∞ gamma := by
    unfold gamma
    refine ContDiff.prodMk (by fun_prop) ?_
    refine contDiff_id.mul ?_
    unfold eta
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg0 : gamma 0 = (1, 0) := by simp [gamma, eta]
  have hg1 : gamma 1 = (0, 1) := by
    have : eta 1 = 1 := eta_one (by norm_num)
    simp [gamma, this]
  have hab : ∀ t : ℝ, 0 ≤ t → t < 1 → gamma t ∈ absDomain := fun t h0 h1 =>
    geom_summable _ _ (gamma_abs_lt t h0 h1)
  have htend : Tendsto along (𝓝[<] 1) (𝓝 1) := by
    have : (fun t => t) =ᶠ[𝓝[<] (1 : ℝ)] along := by
      filter_upwards [Ioo_mem_nhdsLT (show (1/2 : ℝ) < 1 by norm_num)] with t ht
      have h0 : 0 ≤ t := by linarith [ht.1]
      rw [along_eq t h0 ht.2, eta_one ht.1.le]
      have : (1 - t) ≠ 0 := by linarith [ht.2]
      field_simp
    refine Tendsto.congr' this ?_
    exact tendsto_id.mono_left nhdsWithin_le_nhds

  refine ⟨lsc_part, hcd, ?_, ?_, hg0, hg1, ?_, ?_, ?_, ?_, ?_, ?_, along_one, ?_, ?_⟩
  · -- embedding
    have hc : Continuous gamma := hcd.continuous
    have h2 : Topology.IsEmbedding (Prod.fst ∘ gamma) := by
      have : (Prod.fst ∘ gamma) = fun t : ℝ => 1 - t := by funext t; simp [gamma]
      rw [this]
      exact (Homeomorph.subLeft (1 : ℝ)).isEmbedding
    exact Topology.IsEmbedding.of_comp hc continuous_fst h2
  · -- deriv
    intro t
    have hd2 : HasDerivAt (fun t : ℝ => t * eta t)
        (deriv (fun t : ℝ => t * eta t) t) t := by
      have : Differentiable ℝ (fun t : ℝ => t * eta t) := by
        have h : ContDiff ℝ ∞ (fun t : ℝ => t * eta t) := by
          refine contDiff_id.mul ?_
          unfold eta
          exact Real.smoothTransition.contDiff.comp (by fun_prop)
        exact h.differentiable (by simp)
      exact (this t).hasDerivAt
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have := (hd1.prodMk hd2).deriv
    unfold gamma
    rw [this]
    intro h
    have := congrArg Prod.fst h
    simp at this
  · -- Ioo
    intro t ht
    have e1 : (gamma t).1 = 1 - t := rfl
    refine ⟨⟨by rw [e1]; linarith [ht.2], by rw [e1]; linarith [ht.1]⟩, ⟨gamma_snd_nonneg t ht.1.le, ?_⟩⟩
    linarith [gamma_snd_le t ht.1.le, ht.2]
  · -- Icc
    intro t ht
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1
      rw [hg1, along_one]
      refine ⟨?_, le_refl _, by norm_num⟩
      show Summable (fun k => |term 0 1 k|)
      simp [term]
    · refine ⟨hab t ht.1 h1, ?_, ?_⟩
      · rw [along_eq t ht.1 h1]
        have hy0 : 0 ≤ t * eta t := mul_nonneg ht.1 (eta_nonneg t)
        have hyt : t * eta t ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 (eta_le_one t))]
        have hy1 : t * eta t < 1 := by linarith
        apply div_nonneg
        · exact mul_nonneg (by linarith) hy0
        · linarith
      · rw [along_eq t ht.1 h1]
        have hy0 : 0 ≤ t * eta t := mul_nonneg ht.1 (eta_nonneg t)
        have hyt : t * eta t ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 (eta_le_one t))]
        have hy1 : t * eta t < 1 := by linarith
        rw [div_lt_one (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.2 hyt) (by linarith : (0:ℝ) ≤ 1 - t), mul_nonneg hy0 (by linarith : (0:ℝ) ≤ 1 - t)]
  · -- interior
    intro t ht
    rw [mem_interior]
    refine ⟨{z : ℝ × ℝ | |z.2| < 1}, ?_, ?_, gamma_abs_lt t ht.1 ht.2⟩
    · intro z hz
      exact geom_summable _ _ hz
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  · -- not interior
    intro h
    rw [hg1] at h
    have hn : absDomain ∈ nhds ((0 : ℝ), (1 : ℝ)) := mem_interior_iff_mem_nhds.1 h
    have hcont : Tendsto (fun δ : ℝ => (δ, (1 : ℝ))) (nhdsWithin 0 {0}ᶜ) (nhds ((0 : ℝ), (1 : ℝ))) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ := ((hcont.eventually hn).and self_mem_nhdsWithin).exists
    have hδne : δ ≠ 0 := hδ0
    have : Summable (fun k : ℕ => |term δ 1 k|) := hδ
    have h2 : (fun k : ℕ => |term δ 1 k|) = fun _ => |δ| := by funext k; simp [term]
    rw [h2] at this
    exact hδne (abs_eq_zero.1 (by simpa using (summable_const_iff (|δ|)).1 this))
  · -- eta zero
    intro t ht
    have h0 := eta_zero ht.2
    unfold along
    simp [gamma, h0, value, term]
  · -- = t
    intro t ht
    have h0 : 0 ≤ t := by linarith [ht.1]
    rw [along_eq t h0 ht.2, eta_one ht.1]
    have : (1 - t) ≠ 0 := by linarith [ht.2]
    field_simp
  · exact htend
  · -- not cont
    intro hc
    have h1 : Tendsto along (𝓝[<] (1 : ℝ)) (𝓝 (along 1)) := by
      refine hc.tendsto.mono_left (nhdsWithin_le_of_mem ?_)
      exact mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) Ioo_subset_Icc_self
    rw [along_one] at h1
    have := tendsto_nhds_unique h1 htend
    norm_num at this
