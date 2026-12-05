import OMAStatements.S_mo_258235
import Mathlib
open MeasureTheory Set ProbabilityTheory
namespace Son258

lemma riem (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Icc 0 1)) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n ≤ ∫ t in (0 : ℝ)..1, f t ∧
    ∫ t in (0 : ℝ)..1, f t ≤ (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set a : ℕ → ℝ := fun k => (k : ℝ) / n with ha
  have hmem : ∀ k, k ≤ n → a k ∈ Set.Icc (0:ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [ha]; simp only
    rw [div_le_one hnR]; exact_mod_cast hk
  have hle : ∀ k, a k ≤ a (k+1) := by
    intro k; simp only [ha]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have hint : ∀ k < n, IntervalIntegrable f volume (a k) (a (k+1)) := by
    intro k hk
    refine MonotoneOn.intervalIntegrable (hf.mono ?_)
    rw [uIcc_of_le (hle k)]
    intro x hx
    exact ⟨le_trans (hmem k hk.le).1 hx.1, le_trans hx.2 (hmem (k+1) hk).2⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) hint
  have h0 : a 0 = 0 := by simp [ha]
  have hn1 : a n = 1 := by simp [ha, div_self hnR.ne']
  rw [h0, hn1] at hsum
  have hw : ∀ k, a (k+1) - a k = 1 / n := by
    intro k; simp only [ha]; push_cast; field_simp; ring
  have hlow : ∀ k < n, f (a k) * (1 / n) ≤ ∫ x in a k..a (k+1), f x := by
    intro k hk
    have := intervalIntegral.integral_mono_on (hle k) (intervalIntegrable_const (c := f (a k)))
      (hint k hk) (f := fun _ => f (a k)) (g := f) (fun x hx => hf (hmem k hk.le) ?_ hx.1)
    · rw [intervalIntegral.integral_const, hw] at this
      simpa [mul_comm] using this
    · exact ⟨le_trans (hmem k hk.le).1 hx.1, le_trans hx.2 (hmem (k+1) hk).2⟩
  have hup : ∀ k < n, ∫ x in a k..a (k+1), f x ≤ f (a (k+1)) * (1 / n) := by
    intro k hk
    have := intervalIntegral.integral_mono_on (hle k) (hint k hk)
      (intervalIntegrable_const (c := f (a (k+1)))) (f := f) (g := fun _ => f (a (k+1)))
      (fun x hx => hf ⟨le_trans (hmem k hk.le).1 hx.1, le_trans hx.2 (hmem (k+1) hk).2⟩
        (hmem (k+1) hk) hx.2)
    rw [intervalIntegral.integral_const, hw] at this
    simpa [mul_comm] using this
  constructor
  · rw [← hsum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hlow k (Finset.mem_range.1 hk)
    simp only [ha] at this ⊢
    rw [mul_one_div] at this
    exact this
  · rw [← hsum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hup k (Finset.mem_range.1 hk)
    simp only [ha] at this ⊢
    push_cast at this ⊢
    rw [mul_one_div] at this
    exact this
lemma cdf_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : cdf (betaMeasure a b) 1 = 1 := by
  have := isProbabilityMeasureBeta ha hb
  have h0 : betaMeasure a b (Ioi 1) = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_eq_zero measurableSet_Ioi (fun x (hx : 1 < x) => betaPDF_eq_zero_of_one_le hx.le)
  rw [cdf_eq_real, measureReal_def]
  have := prob_compl_eq_one_sub (μ := betaMeasure a b) (measurableSet_Iic (a := (1:ℝ)))
  rw [compl_Iic, h0] at this
  have h1 : 1 ≤ betaMeasure a b (Iic 1) := tsub_eq_zero_iff_le.1 this.symm
  have h2 : betaMeasure a b (Iic 1) = 1 := le_antisymm prob_le_one h1
  rw [h2]; simp

lemma q_mem (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    OMA.S_mo_258235.quantile a b t ∈ Icc (0:ℝ) 1 := by
  have h1 : (1:ℝ) ∈ {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x} :=
    ⟨⟨zero_le_one, le_rfl⟩, by rw [cdf_one a b ha hb]; exact ht.2⟩
  refine ⟨le_csInf ⟨1, h1⟩ (fun x hx => hx.1.1), csInf_le ⟨0, fun x hx => hx.1.1⟩ h1 |>.trans le_rfl⟩

lemma q_mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : MonotoneOn (OMA.S_mo_258235.quantile a b) (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  have h1 : (1:ℝ) ∈ {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x} :=
    ⟨⟨zero_le_one, le_rfl⟩, by rw [cdf_one a b ha hb]; exact ht.2⟩
  exact csInf_le_csInf ⟨0, fun x hx => hx.1.1⟩ ⟨1, h1⟩
    (fun x hx => ⟨hx.1, hst.trans hx.2⟩)

end Son258

theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n h1 h2 h3 h4 hn f L R
  have hm1 := Son258.q_mono a₁ b₁ h1 h2
  have hm2 := Son258.q_mono a₂ b₂ h3 h4
  have hfm : MonotoneOn f (Icc (0:ℝ) 1) := by
    intro s hs t ht hst
    have a1 := Son258.q_mem a₁ b₁ s h1 h2 hs
    have a2 := Son258.q_mem a₂ b₂ s h3 h4 hs
    have c1 := Son258.q_mem a₁ b₁ t h1 h2 ht
    have c2 := Son258.q_mem a₂ b₂ t h3 h4 ht
    exact mul_le_mul (hm1 hs ht hst) (hm2 hs ht hst) a2.1 c1.1
  obtain ⟨hL, hR⟩ := Son258.riem f hfm n hn
  refine ⟨hL, hR, ?_⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have e0 := Son258.q_mem a₁ b₁ 0 h1 h2 ⟨le_rfl, zero_le_one⟩
  have e0' := Son258.q_mem a₂ b₂ 0 h3 h4 ⟨le_rfl, zero_le_one⟩
  have e1 := Son258.q_mem a₁ b₁ 1 h1 h2 ⟨zero_le_one, le_rfl⟩
  have e1' := Son258.q_mem a₂ b₂ 1 h3 h4 ⟨zero_le_one, le_rfl⟩
  have hf0 : 0 ≤ f 0 := mul_nonneg e0.1 e0'.1
  have hf1 : f 1 ≤ 1 := by
    have : f 1 = OMA.S_mo_258235.quantile a₁ b₁ 1 * OMA.S_mo_258235.quantile a₂ b₂ 1 := rfl
    rw [this]
    nlinarith [e1.1, e1'.1, e1.2, e1'.2]
  have hsub : (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) - ∑ i ∈ Finset.range n, f ((i : ℝ) / n)
      = f 1 - f 0 := by
    have := Finset.sum_range_sub (fun k : ℕ => f ((k : ℝ) / n)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at this
    rw [Finset.sum_sub_distrib] at this
    rw [this, div_self hnR.ne']
  have : R - L = (f 1 - f 0) / n := by
    show (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n - (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n = _
    rw [← sub_div, hsub]
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) hnR.le
