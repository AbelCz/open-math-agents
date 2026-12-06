import OMAStatements.S_arxiv_2405_09741

open OMA.S_arxiv_2405_09741 ENNReal NNReal MeasureTheory

namespace Son69c

lemma bs_apply (μ : PMF ℕ) (k : ℕ) :
    binaryStep μ k = ∑' x, μ x * ∑' y, if k = x + y - 1 then μ y else 0 := by
  simp only [binaryStep, PMF.bind_apply, PMF.map_apply]
  congr!

lemma bs0 (μ : PMF ℕ) : binaryStep μ 0 = μ 0 * μ 0 + 2 * (μ 0 * μ 1) := by
  rw [bs_apply]
  have hin : ∀ x, (∑' y, if 0 = x + y - 1 then μ y else 0) =
      ∑ y ∈ Finset.range 2, if 0 = x + y - 1 then μ y else 0 := by
    intro x
    apply tsum_eq_sum
    intro y hy
    simp only [Finset.mem_range, not_lt] at hy
    have : ¬ (0 = x + y - 1) := by omega
    simp [this]
  simp_rw [hin]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
    ring
  · intro x hx
    simp only [Finset.mem_range, not_lt] at hx
    have : ∀ y, ¬ (0 = x + y - 1) := by intro y; omega
    simp [this]

lemma bs1 (μ : PMF ℕ) : binaryStep μ 1 = μ 1 * μ 1 + 2 * (μ 0 * μ 2) := by
  rw [bs_apply]
  have hin : ∀ x, (∑' y, if 1 = x + y - 1 then μ y else 0) =
      ∑ y ∈ Finset.range 3, if 1 = x + y - 1 then μ y else 0 := by
    intro x
    apply tsum_eq_sum
    intro y hy
    simp only [Finset.mem_range, not_lt] at hy
    have : ¬ (1 = x + y - 1) := by omega
    simp [this]
  simp_rw [hin]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
    ring
  · intro x hx
    simp only [Finset.mem_range, not_lt] at hx
    have : ∀ y, ¬ (1 = x + y - 1) := by intro y; omega
    simp [this]



lemma core (a b m : ℕ → ℝ) (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 < c)
    (ha0 : a 0 = 1 - p) (hb0 : b 0 = p * (1 - c))
    (hnn : ∀ k, 0 ≤ a k ∧ 0 ≤ b k ∧ 0 ≤ m k ∧ a k + b k + m k ≤ 1)
    (ha : ∀ k, a (k+1) = a k * a k + 2 * (a k * b k))
    (hb : ∀ k, b (k+1) = b k * b k + 2 * (a k * m k))
    (n : ℕ) (hn : 1 < c * (5/4 : ℝ)^n) : b n ≤ 1/2 := by
  by_contra h
  push Not at h
  have mono : ∀ k, b k ≤ 1/2 → b (k+1) ≤ 1/2 := by
    intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := hnn k
    rw [hb]
    nlinarith [sq_nonneg (a k - (1 - b k)/2), mul_nonneg h2 (by linarith : (0:ℝ) ≤ 1 - 3/2 * b k), mul_nonneg h1 h3]
  have mono' : ∀ k j, b k ≤ 1/2 → b (k+j) ≤ 1/2 := by
    intro k j hk
    induction j with
    | zero => simpa using hk
    | succ j ih => exact mono _ ih
  have hall : ∀ k ≤ n, 1/2 < b k := by
    intro k hk
    by_contra h'
    push Not at h'
    have := mono' k (n - k) h'
    rw [Nat.add_sub_cancel' hk] at this
    linarith
  have step : ∀ k < n, 2/3 < b k ∧ 4/3 * (1 - a k - b k) ≤ 1 - a (k+1) - b (k+1) := by
    intro k hk
    have h1 := hall k hk.le
    have h2 := hall (k+1) hk
    obtain ⟨g1, g2, g3, g4⟩ := hnn k
    have hb' := hb k
    have ha' := ha k
    have hy : 2/3 < b k := by
      by_contra hy
      push Not at hy
      nlinarith [sq_nonneg (a k - (1 - b k)/2), mul_nonneg g1 g3, mul_nonneg g2 (by linarith : (0:ℝ) ≤ 2/3 - b k)]
    refine ⟨hy, ?_⟩
    have ht : 0 ≤ 1 - a k - b k := by linarith
    have hm : a k * m k ≤ a k * (1 - a k - b k) := mul_le_mul_of_nonneg_left (by linarith) g1
    rw [ha', hb']
    nlinarith [mul_nonneg ht ht, mul_nonneg ht g1]
  have grow : ∀ k ≤ n, (4/3 : ℝ)^k * (p * c) ≤ 1 - a k - b k := by
    intro k
    induction k with
    | zero => intro _; rw [ha0, hb0]; simp; nlinarith
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := (step k (by omega)).2
      calc (4/3 : ℝ)^(k+1) * (p * c) = 4/3 * ((4/3)^k * (p*c)) := by ring
        _ ≤ 4/3 * (1 - a k - b k) := by linarith
        _ ≤ _ := by linarith
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := hall 0 le_rfl
      rw [hb0] at this
      simp at hn
      nlinarith
    · exact h0
  have hb0' : 2/3 < b 0 := (step 0 hn1).1
  rw [hb0] at hb0'
  have hc3 : c < 1/3 := by nlinarith
  have hp3 : 2/3 < p * (1 - c) := hb0'
  have hgn := grow n le_rfl
  obtain ⟨g1, g2, g3, g4⟩ := hnn n
  have hs : (4/3 : ℝ)^n = (16/15)^n * (5/4)^n := by
    rw [← mul_pow]; norm_num
  have hpos : 0 < (16/15 : ℝ)^n := by positivity
  have hspos : 0 < (5/4 : ℝ)^n := by positivity
  have hfin : (4/3 : ℝ)^n * (p * c) ≤ 1 := by linarith
  -- p*c*3*(1-c) > 2c
  have key : 2 * c < 3 * (1 - c) * (p * c) := by nlinarith
  -- (16/15)^n * 2 < 3 (1-c)
  have key2 : (16/15 : ℝ)^n * 2 < 3 * (1 - c) := by
    rw [hs] at hfin
    have h1 : (16/15 : ℝ)^n * (5/4)^n * (2 * c) < (16/15)^n * (5/4)^n * (3 * (1 - c) * (p * c)) :=
      mul_lt_mul_of_pos_left key (by positivity)
    have h2 : (16/15 : ℝ)^n * (5/4)^n * (p * c) ≤ 1 := hfin
    have h3 : (16/15 : ℝ)^n * 2 < (16/15)^n * 2 * (c * (5/4)^n) := by
      have := mul_lt_mul_of_pos_left hn (by positivity : (0:ℝ) < (16/15)^n * 2)
      linarith
    nlinarith [mul_nonneg (le_of_lt hpos) (le_of_lt hspos)]
  -- numeric contradiction
  have hn5 : 5 ≤ n := by
    by_contra h5
    push Not at h5
    have hle : (5/4 : ℝ)^n ≤ (5/4)^4 := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  rcases Nat.lt_or_ge n 7 with h7 | h7
  · have : n = 5 ∨ n = 6 := by omega
    rcases this with rfl | rfl
    · norm_num at hn key2
      nlinarith
    · norm_num at hn key2
      nlinarith
  · have : (16/15 : ℝ)^7 ≤ (16/15)^n := pow_le_pow_right₀ (by norm_num) h7
    norm_num at this
    nlinarith


lemma init0 (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (h0 : ν 0 = 0) :
    (initial ν p hp 0).toReal = 1 - p := by
  have : initial ν p hp 0 = 1 - (p : ℝ≥0∞) := by
    simp [initial, PMF.bind_apply, h0]
  rw [this, ENNReal.toReal_sub_of_le (by exact_mod_cast hp) (by simp)]
  simp

lemma init1 (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    (initial ν p hp 1).toReal = p * (ν 1).toReal := by
  have : initial ν p hp 1 = (p : ℝ≥0∞) * ν 1 := by
    simp [initial, PMF.bind_apply]
  rw [this, ENNReal.toReal_mul]
  simp

lemma tail_eq (ν : PMF ℕ) (h0 : ν 0 = 0) : tailMass ν = 1 - (ν 1).toReal := by
  have h : ν.toMeasure (Set.Ici 2) + ν.toMeasure (Set.Ici 2)ᶜ = ν.toMeasure Set.univ :=
    measure_add_measure_compl (measurableSet_Ici)
  have hc : (Set.Ici 2 : Set ℕ)ᶜ = ↑({0, 1} : Finset ℕ) := by
    ext x; simp; omega
  rw [hc, PMF.toMeasure_apply_finset] at h
  simp [h0] at h
  unfold tailMass
  have hne : ν.toMeasure (Set.Ici 2) ≠ ⊤ := measure_ne_top _ _
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hne (PMF.apply_ne_top _ _)] at this
  rw [ENNReal.toReal_one] at this
  linarith


lemma f1 (μ : PMF ℕ) (k : ℕ) : μ k ≠ ⊤ := PMF.apply_ne_top μ k

lemma f2 (μ : PMF ℕ) (i j : ℕ) : μ i * μ j ≠ ⊤ := ENNReal.mul_ne_top (f1 μ i) (f1 μ j)

lemma f3 (μ : PMF ℕ) (i j : ℕ) : 2 * (μ i * μ j) ≠ ⊤ :=
  ENNReal.mul_ne_top (by simp) (f2 μ i j)

lemma real0 (μ : PMF ℕ) : (binaryStep μ 0).toReal =
    (μ 0).toReal * (μ 0).toReal + 2 * ((μ 0).toReal * (μ 1).toReal) := by
  rw [bs0, ENNReal.toReal_add (f2 _ _ _) (f3 _ _ _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp

lemma real1 (μ : PMF ℕ) : (binaryStep μ 1).toReal =
    (μ 1).toReal * (μ 1).toReal + 2 * ((μ 0).toReal * (μ 2).toReal) := by
  rw [bs1, ENNReal.toReal_add (f2 _ _ _) (f3 _ _ _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp

lemma real_sum (μ : PMF ℕ) : (μ 0).toReal + (μ 1).toReal + (μ 2).toReal ≤ 1 := by
  have h : μ 0 + μ 1 + μ 2 ≤ 1 := by
    have := ENNReal.sum_le_tsum (f := fun k => μ k) (Finset.range 3)
    rw [PMF.tsum_coe] at this
    simpa [Finset.sum_range_succ] using this
  have h2 := ENNReal.toReal_mono (by simp) h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1 μ 0, f1 μ 1⟩) (f1 μ 2),
    ENNReal.toReal_add (f1 μ 0) (f1 μ 1)] at h2
  simpa using h2

end Son69c

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp h0 hc n hn
  set c := tailMass ν with hcdef
  have hcc : c = 1 - (ν 1).toReal := Son69c.tail_eq ν h0
  have hn' : 1 < c * (5/4 : ℝ)^n := by
    have h1 : Real.logb (5/4) (1 / c) < n := by
      have := Nat.lt_floor_add_one (Real.logb (5/4) (1 / c))
      have h2 : ((⌊Real.logb (5/4) (1 / c)⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2
      linarith
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h1
    rw [div_lt_iff₀ hc] at h1
    linarith
  have hμ : ∀ k, binaryStep^[k + 1] (initial ν p hp) = binaryStep (binaryStep^[k] (initial ν p hp)) :=
    fun k => Function.iterate_succ_apply' _ _ _
  have := Son69c.core (fun k => ((binaryStep^[k] (initial ν p hp)) 0).toReal)
    (fun k => ((binaryStep^[k] (initial ν p hp)) 1).toReal)
    (fun k => ((binaryStep^[k] (initial ν p hp)) 2).toReal) (p : ℝ) c (by positivity)
    (by exact_mod_cast hp) hc
    (by simpa using Son69c.init0 ν p hp h0)
    (by simp only [Function.iterate_zero, id]; rw [Son69c.init1, hcc]; ring)
    (fun k => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
      Son69c.real_sum _⟩)
    (fun k => by simp only [hμ]; exact Son69c.real0 _)
    (fun k => by simp only [hμ]; exact Son69c.real1 _) n hn'
  exact this
