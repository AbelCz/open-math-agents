import OMAStatements.S_arxiv_1803_10224
import Mathlib
-- Credit: @AbelCz

theorem core_est (q d A j w : ℂ) (M : ℝ) (hq : q ≠ 0) (hd : d ≠ 0) (hj : j = d * (q⁻¹ + A))
    (hA : ‖A‖ ≤ M) (hqM : ‖q‖ * M ≤ 1 / 2) (hw2 : w ^ 2 = 1 - d / j) (hw1 : ‖w - 1‖ < 1) :
    j ≠ 0 ∧ ‖(1 - w) / 2 - q / 4‖ ≤ (4 * M + 2) * ‖q‖ ^ 2 := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hA
  have hqA : ‖q * A‖ ≤ 1 / 2 := by
    rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) hqM
  have h1 : (1 : ℝ) / 2 ≤ ‖1 + q * A‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(q * A))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h1' : 1 + q * A ≠ 0 := by
    intro h; rw [h] at h1; simp at h1; linarith
  have hjq : j = d * (1 + q * A) / q := by
    rw [hj]; field_simp
  have hj0 : j ≠ 0 := by
    rw [hjq]; exact div_ne_zero (mul_ne_zero hd h1') hq
  refine ⟨hj0, ?_⟩
  set u : ℂ := q / (1 + q * A) with hu
  have hdu : d / j = u := by
    rw [hjq, hu]; field_simp
  rw [hdu] at hw2
  set t : ℂ := 1 - w with ht
  have ht1 : ‖t‖ < 1 := by
    rw [ht, ← norm_neg]; simpa using hw1
  have h2t : (1 : ℝ) ≤ ‖2 - t‖ := by
    have := norm_sub_norm_le (2 : ℂ) t
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have htu : t * (2 - t) = u := by
    rw [ht]; linear_combination (-1 : ℂ) * hw2
  have hu_norm : ‖u‖ ≤ 2 * ‖q‖ := by
    rw [hu, norm_div]
    have hp : 0 < ‖1 + q * A‖ := by linarith
    rw [div_le_iff₀ hp]
    nlinarith [norm_nonneg q]
  have ht_norm : ‖t‖ ≤ 2 * ‖q‖ := by
    have : ‖t‖ * ‖2 - t‖ = ‖u‖ := by rw [← norm_mul, htu]
    nlinarith [norm_nonneg t]
  have huq : u - q = -(q ^ 2 * A) / (1 + q * A) := by
    rw [hu]; field_simp; ring
  have huq_norm : ‖u - q‖ ≤ 2 * M * ‖q‖ ^ 2 := by
    rw [huq, norm_div, norm_neg, norm_mul, norm_pow]
    have hp : 0 < ‖1 + q * A‖ := by linarith
    rw [div_le_iff₀ hp]
    have : ‖q‖ ^ 2 * ‖A‖ ≤ ‖q‖ ^ 2 * M := mul_le_mul_of_nonneg_left hA (by positivity)
    have h5 : M * ‖q‖ ^ 2 * (1 / 2) ≤ M * ‖q‖ ^ 2 * ‖1 + q * A‖ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have key : (2 * t - q) * (2 - t) = 2 * (u - q) + q * t := by
    linear_combination 2 * htu
  have hkn : ‖2 * t - q‖ ≤ (4 * M + 2) * ‖q‖ ^ 2 := by
    have e : ‖(2 * t - q) * (2 - t)‖ = ‖2 * (u - q) + q * t‖ := by rw [key]
    rw [norm_mul] at e
    have b1 : ‖2 * (u - q) + q * t‖ ≤ 2 * ‖u - q‖ + ‖q‖ * ‖t‖ := by
      calc _ ≤ ‖2 * (u - q)‖ + ‖q * t‖ := norm_add_le _ _
        _ = 2 * ‖u - q‖ + ‖q‖ * ‖t‖ := by
          rw [norm_mul, norm_mul]; simp
    have b2 : ‖2 * t - q‖ ≤ ‖2 * t - q‖ * ‖2 - t‖ := by
      nlinarith [norm_nonneg (2 * t - q)]
    have : ‖q‖ * ‖t‖ ≤ ‖q‖ * (2 * ‖q‖) := mul_le_mul_of_nonneg_left ht_norm (norm_nonneg _)
    nlinarith [sq_nonneg ‖q‖]
  have : (1 - w) / 2 - q / 4 = (2 * t - q) / 4 := by rw [ht]; ring
  rw [this, norm_div]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have : 0 ≤ (4 * M + 2) * ‖q‖ ^ 2 := by positivity
  linarith

theorem core_u (q d A j : ℂ) (M : ℝ) (hq : q ≠ 0) (hd : d ≠ 0) (hj : j = d * (q⁻¹ + A))
    (hA : ‖A‖ ≤ M) (hqM : ‖q‖ * M ≤ 1 / 2) : j ≠ 0 ∧ ‖d / j‖ ≤ 2 * ‖q‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hA
  have hqA : ‖q * A‖ ≤ 1 / 2 := by
    rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) hqM
  have h1 : (1 : ℝ) / 2 ≤ ‖1 + q * A‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(q * A))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have h1' : 1 + q * A ≠ 0 := by
    intro h; rw [h] at h1; simp at h1; linarith
  have hjq : j = d * (1 + q * A) / q := by
    rw [hj]; field_simp
  have hj0 : j ≠ 0 := by
    rw [hjq]; exact div_ne_zero (mul_ne_zero hd h1') hq
  refine ⟨hj0, ?_⟩
  have hdu : d / j = q / (1 + q * A) := by
    rw [hjq]; field_simp
  rw [hdu, norm_div]
  have hp : 0 < ‖1 + q * A‖ := by linarith
  rw [div_le_iff₀ hp]
  nlinarith [norm_nonneg q]

open OMA.S_arxiv_1803_10224 in
open Filter Asymptotics in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  have hAt : Tendsto A (𝓝[≠] (0 : ℂ)) (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  set M : ℝ := ‖A 0‖ + 1 with hMdef
  have hAb : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖A q‖ ≤ M :=
    (hAt.norm.eventually (gt_mem_nhds (lt_add_one ‖A 0‖))).mono (fun q hq => hq.le)
  have hqM : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖q‖ * M ≤ 1 / 2 := by
    have h := ((continuous_norm.mul_const M).tendsto (0 : ℂ)).eventually
      (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ * M < 1 / 2))
    exact (h.filter_mono nhdsWithin_le_nhds).mono (fun q hq => hq.le)
  have hq0 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 := self_mem_nhdsWithin
  have hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ≠ 0 ∧ ‖A q‖ ≤ M ∧ ‖q‖ * M ≤ 1 / 2 ∧
      j q = d * (q⁻¹ + A q) :=
    hq0.and (hAb.and (hqM.and hj))
  have hu : Tendsto (fun q => d / j q) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q : ℂ => 2 * ‖q‖)
    · exact hE.mono (fun q ⟨h1, h2, h3, h4⟩ => (core_u q d (A q) (j q) M h1 hd h4 h2 h3).2)
    · have : Tendsto (fun q : ℂ => 2 * ‖q‖) (𝓝 (0 : ℂ)) (𝓝 (2 * ‖(0 : ℂ)‖)) :=
        (continuous_norm.const_mul 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
  set e : ℂ := ((2 : ℕ) : ℂ)⁻¹ with he
  set w : ℂ → ℂ := fun q => (1 - d / j q) ^ e with hwdef
  have hwt : Tendsto w (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ => z ^ e) 1 := continuousAt_cpow_const
      (Complex.one_mem_slitPlane)
    have h1 : Tendsto (fun q => 1 - d / j q) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using hu.const_sub 1
    have := hc.tendsto.comp h1
    have h2 : (1 : ℂ) ^ e = 1 := Complex.one_cpow e
    rw [h2] at this
    exact this
  have hw2 : ∀ q, w q ^ 2 = 1 - d / j q := fun q =>
    Complex.cpow_nat_inv_pow (1 - d / j q) (by norm_num : (2 : ℕ) ≠ 0)
  have hw1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖w q - 1‖ < 1 / 2 := by
    have := hwt.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
    exact this.mono (fun q hq => by simpa [dist_eq_norm] using hq)
  have hs2 : ∀ q, ((j q) ^ e) ^ 2 = j q := fun q =>
    Complex.cpow_nat_inv_pow (j q) (by norm_num : (2 : ℕ) ≠ 0)
  have hall : ∀ᶠ q in 𝓝[≠] (0 : ℂ), j q ≠ 0 ∧ ‖w q - 1‖ < 1 / 2 ∧
      ‖(1 - w q) / 2 - q / 4‖ ≤ (4 * M + 2) * ‖q‖ ^ 2 := by
    filter_upwards [hE, hw1] with q ⟨h1, h2, h3, h4⟩ h5
    have := core_est q d (A q) (j q) (w q) M h1 hd h4 h2 h3 (hw2 q) (by linarith)
    exact ⟨this.1, h5, this.2⟩
  refine ⟨fun q => (1 - w q) / 2, fun q => (j q) ^ e * w q, fun q => (j q) ^ e, ?_, ?_, ?_⟩
  · apply IsBigO.of_bound (4 * M + 2)
    filter_upwards [hall] with q ⟨_, _, h3⟩
    simpa [norm_pow] using h3
  · filter_upwards [hall] with q ⟨h1, h2, _⟩
    have hs : (j q) ^ e ≠ 0 := by
      intro h; apply h1; rw [← hs2 q, h]; ring
    have hw1' : w q + 1 ≠ 0 := by
      intro h
      have : w q - 1 = -2 := by linear_combination h
      rw [this] at h2; norm_num at h2
    have hjw : j q * w q ^ 2 = j q - d := by rw [hw2 q]; field_simp
    refine ⟨?_, hs2 q, ?_, ?_, ?_⟩
    · rw [mul_pow, hs2 q]; exact hjw
    · intro h; apply hw1'; linear_combination (-2 : ℂ) * h
    · intro h
      have : (j q) ^ e * (w q + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hs h
      · exact hw1' h
    · have hx : (1 - w q) / 2 - 1 ≠ 0 := by
        intro h; apply hw1'; linear_combination (-2 : ℂ) * h
      have hr : (j q) ^ e * w q + (j q) ^ e ≠ 0 := by
        have : (j q) ^ e * w q + (j q) ^ e = (j q) ^ e * (w q + 1) := by ring
        rw [this]; exact mul_ne_zero hs hw1'
      rw [div_eq_div_iff hx hr]
      ring
  · intro y r' s' hy hev
    have hy' : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖y q‖ < 1 / 4 := by
      have := hy.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))
      exact this.mono (fun q hq => by simpa [dist_eq_norm] using hq)
    filter_upwards [hall, hev, hy'] with q ⟨h1, h2, _⟩ ⟨hr2, hs2', hy1, hrs, hyeq⟩ hyn
    rw [div_eq_div_iff hy1 hrs] at hyeq
    have hs0 : s' q ≠ 0 := by
      intro h; apply h1; rw [← hs2', h]; ring
    have hrr : r' q = s' q * (1 - 2 * y q) := by linear_combination hyeq
    have hjw : j q * w q ^ 2 = j q - d := by rw [hw2 q]; field_simp
    have hz : j q * ((1 - 2 * y q) ^ 2 - w q ^ 2) = 0 := by
      linear_combination (-(1 - 2 * y q) ^ 2) * hs2' + hr2
        - (s' q * (1 - 2 * y q) + r' q) * hrr - hjw
    have hz2 : (1 - 2 * y q) ^ 2 - w q ^ 2 = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h h1
      · exact h
    have hne : 1 - 2 * y q + w q ≠ 0 := by
      intro h
      have h3 : ‖2 * y q - (w q - 1)‖ = 2 := by
        have : 2 * y q - (w q - 1) = 2 := by linear_combination -h
        rw [this]; simp
      have h4 : ‖2 * y q - (w q - 1)‖ ≤ ‖2 * y q‖ + ‖w q - 1‖ := norm_sub_le _ _
      have h5 : ‖(2 : ℂ) * y q‖ = 2 * ‖y q‖ := by simp
      rw [h5] at h4
      linarith
    have hz3 : (1 - 2 * y q - w q) * (1 - 2 * y q + w q) = 0 := by
      linear_combination hz2
    rcases mul_eq_zero.1 hz3 with h | h
    · show y q = (1 - w q) / 2
      linear_combination (-1 / 2 : ℂ) * h
    · exact absurd h hne
