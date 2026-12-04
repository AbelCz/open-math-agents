import OMAStatements.S_arxiv_2610_35760
import Mathlib

-- Credit: @AbelCz
open scoped ENNReal
open MeasureTheory

theorem window_bound (L h : ℝ) (σ : Measure ℝ) [IsFiniteMeasure σ] (hL : 0 < L) (h0 : 0 < h) (h1 : h < 1)
    (n : ℕ) :
    ∫⁻ a in Set.Ioc (L * (1 - h) ^ n) L, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : L * (1 - h) ^ (n + 1) ≤ L * (1 - h) ^ n := by
      rw [pow_succ]
      have : 0 < L * (1 - h) ^ n := by positivity
      nlinarith
    have hxL : L * (1 - h) ^ n ≤ L := by
      have : (1 - h) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    have hunion : Set.Ioc (L * (1 - h) ^ (n + 1)) L =
        Set.Ioc (L * (1 - h) ^ (n + 1)) (L * (1 - h) ^ n) ∪ Set.Ioc (L * (1 - h) ^ n) L :=
      (Set.Ioc_union_Ioc_eq_Ioc hx hxL).symm
    have hwin : ∫⁻ a in Set.Ioc (L * (1 - h) ^ (n + 1)) (L * (1 - h) ^ n),
        1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ 1 := by
      set x := L * (1 - h) ^ (n + 1) with hxdef
      have hxn : L * (1 - h) ^ n * (1 - h) = x := by rw [hxdef, pow_succ]; ring
      calc ∫⁻ a in Set.Ioc x (L * (1 - h) ^ n), 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ
          ≤ ∫⁻ a in Set.Ioc x (L * (1 - h) ^ n), 1 / σ (Set.Icc x L) ∂σ := by
            apply setLIntegral_mono' measurableSet_Ioc
            intro a ha
            apply ENNReal.div_le_div_left
            apply measure_mono
            apply Set.Icc_subset_Icc_left
            have : a * (1 - h) ≤ L * (1 - h) ^ n * (1 - h) :=
              mul_le_mul_of_nonneg_right ha.2 (by linarith)
            linarith
        _ = 1 / σ (Set.Icc x L) * σ (Set.Ioc x (L * (1 - h) ^ n)) := by
            rw [setLIntegral_const]
        _ ≤ 1 := by
            have hsub : σ (Set.Ioc x (L * (1 - h) ^ n)) ≤ σ (Set.Icc x L) :=
              measure_mono (fun y hy => ⟨hy.1.le, hy.2.trans hxL⟩)
            by_cases hz : σ (Set.Icc x L) = 0
            · have : σ (Set.Ioc x (L * (1 - h) ^ n)) = 0 := le_antisymm (hz ▸ hsub) bot_le
              rw [this]; simp
            · have hne : σ (Set.Icc x L) ≠ ⊤ := measure_ne_top _ _
              rw [one_div, ENNReal.inv_mul_le_iff hz hne]
              simpa using hsub
    calc ∫⁻ a in Set.Ioc (L * (1 - h) ^ (n + 1)) L, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ
        = ∫⁻ a in Set.Ioc (L * (1 - h) ^ (n + 1)) (L * (1 - h) ^ n) ∪ Set.Ioc (L * (1 - h) ^ n) L,
            1 / σ (Set.Icc (a * (1 - h)) L) ∂σ := by rw [← hunion]
      _ ≤ _ + _ := lintegral_union_le _ _ _
      _ ≤ 1 + (n : ℝ≥0∞) := add_le_add hwin ih
      _ = ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35760.main := by
  intro ℓ L hℓ hℓL σ hσ hsupp h h0 hh
  have hL : 0 < L := hℓ.trans hℓL
  have h1 : h < 1 := by linarith
  -- number of windows
  set N : ℕ := ⌊(L / ℓ - 1) / h⌋₊ + 1 with hN
  have hNgt : (L / ℓ - 1) / h < N := by
    rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hpow : (1 - h) ^ N * L < ℓ := by
    have hb : 1 + (N : ℝ) * h ≤ (1 + h) ^ N := one_add_mul_le_pow (by linarith) N
    have hinv : (1 + h) * (1 - h) ≤ 1 := by nlinarith
    have hp : (1 - h) ^ N * (1 + h) ^ N ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hpos : 0 < (1 - h) ^ N := pow_pos (by linarith) N
    have hlt : L / ℓ < 1 + N * h := by
      have := (div_lt_iff₀ h0).1 hNgt
      linarith
    have : (1 - h) ^ N * (1 + N * h) ≤ 1 := by nlinarith
    have hlt' : L < ℓ * (1 + N * h) := by
      have := (div_lt_iff₀ hℓ).1 hlt
      linarith
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  have hmain : ∫⁻ a, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ ≤ ENNReal.ofReal (2 * L / ℓ / h) := by
    have hrest : ∫⁻ a, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ =
        ∫⁻ a in Set.Ioc (L * (1 - h) ^ N) L, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ := by
      have hae : ∀ᵐ a ∂σ, a ∈ Set.Ioc (L * (1 - h) ^ N) L := by
        have : ∀ᵐ a ∂σ, a ∈ Set.Icc ℓ L := by
          rw [ae_iff]; exact hsupp
        filter_upwards [this] with a ha
        exact ⟨by nlinarith [ha.1], ha.2⟩
      rw [Measure.restrict_eq_self_of_ae_mem hae]
    rw [hrest]
    refine (window_bound L h σ hL h0 h1 N).trans ?_
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hfl : (N : ℝ) ≤ (L / ℓ - 1) / h + 1 := by
      rw [hN]; push_cast
      have := Nat.floor_le (show 0 ≤ (L / ℓ - 1) / h by
        apply div_nonneg _ h0.le
        have : 1 ≤ L / ℓ := by rw [le_div_iff₀ hℓ]; linarith
        linarith)
      linarith
    have : (L / ℓ - 1) / h + 1 ≤ 2 * L / ℓ / h := by
      have hr : 1 < L / ℓ := by rw [lt_div_iff₀ hℓ]; linarith
      rw [div_add_one h0.ne', div_le_div_iff_of_pos_right h0] 
      · have : 2 * L / ℓ = 2 * (L / ℓ) := by ring
        rw [this]; linarith
    linarith
  refine ⟨?_, hmain⟩
  have hmeas : Measurable (fun a : ℝ => σ (Set.Icc (a * (1 - h)) L)) := by
    apply Antitone.measurable
    intro a b hab
    apply measure_mono
    apply Set.Icc_subset_Icc_left
    exact mul_le_mul_of_nonneg_right hab (by linarith)
  have hm2 : Measurable (fun a : ℝ => 1 / σ (Set.Icc (a * (1 - h)) L)) := by
    simp only [one_div]; exact hmeas.inv
  have hfin := ae_lt_top hm2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmain)
  filter_upwards [hfin] with a ha
  rw [one_div] at ha
  exact pos_iff_ne_zero.2 (fun h0 => by rw [h0] at ha; simp at ha)
