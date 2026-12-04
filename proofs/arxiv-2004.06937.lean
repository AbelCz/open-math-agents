import OMAStatements.S_arxiv_2004_06937

namespace OMA.Fab

open Filter Topology

lemma alg (A ε p q : ℝ) (a b d : ℂ)
    (h : ((A : ℂ) - (ε : ℂ) * Complex.I) * a = (p : ℂ) * b + (q : ℂ) * d) :
    ε * ‖a‖ ^ 2 = p * (b.re * a.im - b.im * a.re) - q * (a.re * d.im - a.im * d.re) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination a.im * hre - a.re * him

lemma tri (A ε p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (a b d : ℂ)
    (h : ((A : ℂ) - (ε : ℂ) * Complex.I) * a = (p : ℂ) * b + (q : ℂ) * d) :
    A * ‖a‖ ≤ p * ‖b‖ + q * ‖d‖ := by
  have h1 : ‖((A : ℂ) - (ε : ℂ) * Complex.I) * a‖ ≤ p * ‖b‖ + q * ‖d‖ := by
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp,
      Real.norm_of_nonneg hq]
  have h2 : A ≤ ‖(A : ℂ) - (ε : ℂ) * Complex.I‖ := by
    have := Complex.re_le_norm ((A : ℂ) - (ε : ℂ) * Complex.I)
    simpa using this
  rw [norm_mul] at h1
  nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_right h2 (norm_nonneg a)]

lemma dbound (a b : ℂ) : |a.re * b.im - a.im * b.re| ≤ ‖a‖ * ‖b‖ := by
  have h := Complex.abs_im_le_norm ((starRingEnd ℂ) a * b)
  rw [norm_mul, Complex.norm_conj] at h
  have e : ((starRingEnd ℂ) a * b).im = a.re * b.im - a.im * b.re := by
    simp [Complex.mul_im]; ring
  rw [e] at h
  exact h

lemma realcore (c μ : ℝ) (hc : 1 < c) (r : ℕ → ℝ) (r0 : ∀ n, 0 ≤ r n)
    (R1 : ∀ k : ℕ, (c * ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * μ) * r (k + 1) ≤
      ((k : ℝ) + 1) * k / 2 * r k + ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 * r (k + 2))
    (htend : Tendsto (fun n => r n ^ 2) atTop (𝓝 0)) :
    ∃ (K : ℕ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧ (∀ k : ℕ, K ≤ k → r (k + 1) ≤ r k) ∧
      ∀ j : ℕ, r (K + 1 + j) ≤ θ ^ j * r (K + 1) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (c - 1) / 2 := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; linarith
  have hc2 : c = 1 + 2 * g := by rw [hg]; ring
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → |μ| ≤ g * ((k : ℝ) + 1) := by
    obtain ⟨K, hK⟩ := exists_nat_ge (|μ| / g)
    refine ⟨K, fun k hk => ?_⟩
    have h0 : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    have h1 : |μ| ≤ K * g := by rwa [div_le_iff₀ hgpos] at hK
    nlinarith
  have F : ∀ k : ℕ, K ≤ k →
      (1 + g) * ((k : ℝ) + 1) ^ 2 ≤ c * ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * μ := by
    intro k hk
    have h1 := hK k hk
    have h2 : -|μ| ≤ μ := neg_abs_le μ
    have h3 : 0 ≤ ((k : ℝ) + 1) * (g * ((k : ℝ) + 1) + μ) :=
      mul_nonneg (by positivity) (by linarith)
    rw [hc2]
    nlinarith [h3]
  have M : ∀ k : ℕ, K ≤ k → r (k + 1) ≤ r k := by
    intro k hk
    by_contra hlt
    rw [not_le] at hlt
    have inc : ∀ j : ℕ, r (k + j) < r (k + j + 1) := by
      intro j
      induction j with
      | zero => exact hlt
      | succ j ih =>
        have hF := F (k + j) (by omega)
        have hR := R1 (k + j)
        show r (k + j + 1) < r (k + j + 2)
        by_contra hcon
        rw [not_lt] at hcon
        have hr1 : 0 < r (k + j + 1) := lt_of_le_of_lt (r0 _) ih
        obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((k + j : ℕ) : ℝ) := ⟨_, rfl⟩
        rw [← hx] at hF hR
        have hx0 : 0 ≤ x := by rw [hx]; positivity
        have hp : (0 : ℝ) ≤ (x + 1) * x / 2 := by positivity
        have hq : (0 : ℝ) ≤ (x + 1) * (x + 2) / 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left ih.le hp, mul_le_mul_of_nonneg_left hcon hq,
          mul_le_mul_of_nonneg_right hF hr1.le,
          mul_pos hgpos (mul_pos hr1 (by positivity : (0 : ℝ) < (x + 1) ^ 2))]
    have ge : ∀ j : ℕ, r (k + 1) ≤ r (k + j + 1) := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (inc (j + 1)).le
    have hpos : 0 < r (k + 1) ^ 2 := by
      have := lt_of_le_of_lt (r0 k) hlt
      positivity
    have hev := (tendsto_order.1 htend).2 _ hpos
    obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop (k + 1))).exists
    have h4 := ge (n - k - 1)
    rw [show k + (n - k - 1) + 1 = n by omega] at h4
    nlinarith [r0 (k + 1), r0 n]
  have G : ∀ k : ℕ, K + 1 ≤ k → (1 + 2 * g) * r (k + 1) ≤ r k := by
    intro k hk
    have hF := F k (by omega)
    have hR := R1 k
    have hM := M (k + 1) (by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hp : (0 : ℝ) < ((k : ℝ) + 1) * k / 2 := by
      have : (0 : ℝ) < ((k : ℝ) + 1) * k := mul_pos (by linarith) (by linarith)
      linarith
    have key : ((k : ℝ) + 1) * k / 2 * ((1 + 2 * g) * r (k + 1)) ≤ ((k : ℝ) + 1) * k / 2 * r k := by
      nlinarith [mul_le_mul_of_nonneg_right hF (r0 (k + 1)),
        mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2),
        mul_nonneg hgpos.le (mul_nonneg (r0 (k + 1)) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))]
    exact le_of_mul_le_mul_left key hp
  have h12 : (0 : ℝ) < 1 + 2 * g := by linarith
  refine ⟨K, 1 / (1 + 2 * g), by positivity, by rw [div_lt_one h12]; linarith, M, ?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := G (K + 1 + j) (by omega)
    have h1 : r (K + 1 + j + 1) ≤ 1 / (1 + 2 * g) * r (K + 1 + j) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h12]
      linarith
    calc r (K + 1 + (j + 1)) ≤ 1 / (1 + 2 * g) * r (K + 1 + j) := h1
      _ ≤ 1 / (1 + 2 * g) * ((1 / (1 + 2 * g)) ^ j * r (K + 1)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / (1 + 2 * g)) ^ (j + 1) * r (K + 1) := by ring

lemma core (c ε μ : ℝ) (hc : 1 < c) (hε : ε ≠ 0) (v : ℕ → ℂ)
    (hrec : ∀ k : ℕ, (((c * ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * μ : ℝ) : ℂ) - (ε : ℂ) * Complex.I)
      * v (k + 1) = ((((k : ℝ) + 1) * (k : ℝ) / 2 : ℝ) : ℂ) * v k +
        ((((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 : ℝ) : ℂ) * v (k + 2))
    (hs : Summable fun n => ‖v n‖ ^ 2) : ∀ k, v (k + 1) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun n => ‖v n‖ := ⟨_, rfl⟩
  have r0 : ∀ n, 0 ≤ r n := fun n => by rw [hr]; exact norm_nonneg _
  have R1 : ∀ k : ℕ, (c * ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * μ) * r (k + 1) ≤
      ((k : ℝ) + 1) * k / 2 * r k + ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 * r (k + 2) := fun k => by
    rw [hr]
    exact tri _ ε _ _ (by positivity) (by positivity) _ _ _ (hrec k)
  have htend : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) := by
    rw [hr]; exact hs.tendsto_atTop_zero
  obtain ⟨K, θ, hθ0, hθ1, M, geo⟩ := realcore c μ hc r r0 R1 htend
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun k : ℕ => ((k : ℝ) + 1) * k / 2 *
      ((v k).re * (v (k + 1)).im - (v k).im * (v (k + 1)).re) := ⟨_, rfl⟩
  have R2 : ∀ k : ℕ, ε * r (k + 1) ^ 2 = T k - T (k + 1) := by
    intro k
    have h := alg _ ε _ _ _ _ _ (hrec k)
    rw [hr, hT]
    simp only
    rw [h]
    push_cast
    ring
  have Tsum : ∀ N : ℕ, ε * ∑ i ∈ Finset.range N, r (i + 1) ^ 2 = - T N := by
    intro N
    rw [Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range N, ε * r (i + 1) ^ 2 = ∑ i ∈ Finset.range N, (T i - T (i + 1)) :=
      Finset.sum_congr rfl fun i _ => R2 i
    rw [h1, Finset.sum_range_sub']
    have hT0 : T 0 = 0 := by rw [hT]; simp
    rw [hT0, zero_sub]
  have Tb : ∀ N : ℕ, |T N| ≤ ((N : ℝ) + 1) ^ 2 * (r N * r (N + 1)) := by
    intro N
    rw [hT, hr]
    simp only
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 : ((N : ℝ) + 1) * N / 2 ≤ ((N : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact mul_le_mul h1 (dbound (v N) (v (N + 1))) (abs_nonneg _) (by positivity)
  intro k
  have hb : ∀ j : ℕ, k ≤ j → |ε| * r (k + 1) ^ 2 ≤
      (((K : ℝ) + 2) ^ 2 * r (K + 1) ^ 2 / θ ^ 2) * ((((j + 1 : ℕ) : ℝ)) ^ 2 * (θ ^ 2) ^ (j + 1)) := by
    intro j hj
    have h1 : r (k + 1) ^ 2 ≤ ∑ i ∈ Finset.range (K + 1 + j), r (i + 1) ^ 2 :=
      Finset.single_le_sum (f := fun i => r (i + 1) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 : |ε| * ∑ i ∈ Finset.range (K + 1 + j), r (i + 1) ^ 2 = |T (K + 1 + j)| := by
      rw [← abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (r (i + 1))), ← abs_mul, Tsum,
        abs_neg]
    have h3 := Tb (K + 1 + j)
    have h4 : r (K + 1 + j + 1) ≤ r (K + 1 + j) := M (K + 1 + j) (by omega)
    have h5 : r (K + 1 + j) ≤ θ ^ j * r (K + 1) := geo j
    have h6 : (((K + 1 + j : ℕ) : ℝ) + 1) ≤ ((K : ℝ) + 2) * ((j + 1 : ℕ) : ℝ) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) j]
    have hrN := r0 (K + 1 + j)
    have hN0 : (0 : ℝ) ≤ ((K + 1 + j : ℕ) : ℝ) + 1 := by positivity
    calc |ε| * r (k + 1) ^ 2
        ≤ |ε| * ∑ i ∈ Finset.range (K + 1 + j), r (i + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |T (K + 1 + j)| := h2
      _ ≤ (((K + 1 + j : ℕ) : ℝ) + 1) ^ 2 * (r (K + 1 + j) * r (K + 1 + j + 1)) := h3
      _ ≤ (((K + 1 + j : ℕ) : ℝ) + 1) ^ 2 * (r (K + 1 + j) * r (K + 1 + j)) := by gcongr
      _ ≤ (((K : ℝ) + 2) * ((j + 1 : ℕ) : ℝ)) ^ 2 *
          ((θ ^ j * r (K + 1)) * (θ ^ j * r (K + 1))) :=
          mul_le_mul (pow_le_pow_left₀ hN0 h6 2) (mul_le_mul h5 h5 hrN (hrN.trans h5))
            (mul_nonneg hrN hrN) (by positivity)
      _ = (((K : ℝ) + 2) ^ 2 * r (K + 1) ^ 2 / θ ^ 2) *
          ((((j + 1 : ℕ) : ℝ)) ^ 2 * (θ ^ 2) ^ (j + 1)) := by
          field_simp
          ring
  have hs2 : |θ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hlim : Tendsto (fun j : ℕ => (((K : ℝ) + 2) ^ 2 * r (K + 1) ^ 2 / θ ^ 2) *
      ((((j + 1 : ℕ) : ℝ)) ^ 2 * (θ ^ 2) ^ (j + 1))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hs2).comp
      (tendsto_add_atTop_nat 1)).const_mul (((K : ℝ) + 2) ^ 2 * r (K + 1) ^ 2 / θ ^ 2)
    rw [mul_zero] at h
    exact h
  have hle : |ε| * r (k + 1) ^ 2 ≤ 0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨k, hb⟩)
  have hsq : r (k + 1) ^ 2 = 0 := by
    have := abs_pos.mpr hε
    nlinarith [sq_nonneg (r (k + 1))]
  have hz : r (k + 1) = 0 := by
    rcases pow_eq_zero_iff (two_ne_zero) |>.mp hsq with h
    exact h
  rw [hr] at hz
  exact norm_eq_zero.mp hz

open OMA.S_arxiv_2004_06937 Set MeasureTheory

lemma cos_lt_one' {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * Real.pi) : Real.cos t < 1 := by
  have hne : Real.cos t ≠ 1 := fun h => by
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h1).mp h
    linarith
  exact lt_of_le_of_ne (Real.cos_le_one t) hne

lemma qc : QuantumComplete := by
  intro ε u hε hSI hEq
  have hmem : ∀ᵐ y ∂transverseMeasure, y ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hSI.2.1, hEq, hmem] with y hsum heq hy
  have hc : 1 < 2 - Real.cos y := by
    have := cos_lt_one' hy.1 hy.2
    linarith
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  funext m n
  show u y m n = 0
  have hsm : Summable (fun n : ℤ => ‖u y m n‖ ^ 2) :=
    hsum.comp_injective (i := fun n : ℤ => (m, n)) (fun a b h => by simpa using h)
  have E := heq m
  rcases lt_trichotomy n 0 with hn | hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    refine core (2 - Real.cos y) ε (-(m : ℝ)) hc hε0 (fun j : ℕ => u y m (-(j : ℤ))) ?_ ?_ k
    · intro j
      have h := E (-((j : ℤ) + 1))
      unfold FourierEquation at h
      have i1 : (-((j : ℤ) + 1) - 1) = -((j : ℤ) + 2) := by ring
      have i2 : (-((j : ℤ) + 1) + 1) = -(j : ℤ) := by ring
      rw [i1, i2] at h
      show (((((2 - Real.cos y) * ((j : ℝ) + 1) ^ 2 + ((j : ℝ) + 1) * (-(m : ℝ)) : ℝ) : ℂ)) -
        (ε : ℂ) * Complex.I) * u y m (-((j + 1 : ℕ) : ℤ)) =
        ((((j : ℝ) + 1) * (j : ℝ) / 2 : ℝ) : ℂ) * u y m (-(j : ℤ)) +
        ((((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 : ℝ) : ℂ) * u y m (-((j + 2 : ℕ) : ℤ))
      push_cast at h ⊢
      linear_combination h
    · exact hsm.comp_injective (i := fun j : ℕ => -(j : ℤ)) (fun a b h => by simpa using h)
  · subst hn
    have h := E 0
    unfold FourierEquation at h
    simp only [Int.cast_zero] at h
    have h2 : ((ε : ℂ) * Complex.I) * u y m 0 = 0 := by linear_combination (-1 : ℂ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact hε0 (by exact_mod_cast h4)
      · exact Complex.I_ne_zero h4
    · exact h3
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    refine core (2 - Real.cos y) ε (m : ℝ) hc hε0 (fun j : ℕ => u y m (j : ℤ)) ?_ ?_ k
    · intro j
      have h := E ((j : ℤ) + 1)
      unfold FourierEquation at h
      have i1 : (((j : ℤ) + 1) - 1) = (j : ℤ) := by ring
      have i2 : (((j : ℤ) + 1) + 1) = (j : ℤ) + 2 := by ring
      rw [i1, i2] at h
      show (((((2 - Real.cos y) * ((j : ℝ) + 1) ^ 2 + ((j : ℝ) + 1) * (m : ℝ) : ℝ) : ℂ)) -
        (ε : ℂ) * Complex.I) * u y m ((j + 1 : ℕ) : ℤ) =
        ((((j : ℝ) + 1) * (j : ℝ) / 2 : ℝ) : ℂ) * u y m (j : ℤ) +
        ((((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 : ℝ) : ℂ) * u y m ((j + 2 : ℕ) : ℤ)
      push_cast at h ⊢
      linear_combination h
    · exact hsm.comp_injective (i := fun j : ℕ => (j : ℤ)) (fun a b h => by simpa using h)

lemma not_cc : ¬ ClassicalComplete := by
  intro h
  obtain ⟨p, hpdef⟩ : ∃ p : Path, p = ⟨fun t => t, fun _ => 0,
    fun t => -Real.sin t / (1 - Real.cos t), fun t => (1 - Real.cos t)⁻¹, fun _ => 0,
    fun _ => -1⟩ := ⟨_, rfl⟩
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < 1 - Real.cos t := fun t ht => by
    have := cos_lt_one' ht.1 (lt_trans ht.2 hpi)
    linarith
  have hp : Integrates p (Ioo 0 1) := by
    intro t ht
    have hd := (hne t ht).ne'
    have h2 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_sub 1
    rw [hpdef]
    refine ⟨?_, hasDerivAt_const t 0, ?_, ?_, ?_, hasDerivAt_const t (-1)⟩
    · have e : 2 * coefficient t 0 * (1 - Real.cos t)⁻¹ + -1 = 1 := by
        unfold coefficient
        rw [Real.cos_zero]
        field_simp
        ring
      show HasDerivAt (fun t : ℝ => t) (2 * coefficient t 0 * (1 - Real.cos t)⁻¹ + -1) t
      rw [e]
      exact hasDerivAt_id t
    · have h1 : HasDerivAt (fun t => -Real.sin t) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
      have h3 := h1.fun_div h2 hd
      have e : (1 - Real.cos t)⁻¹ =
          (-Real.cos t * (1 - Real.cos t) - -Real.sin t * Real.sin t) / (1 - Real.cos t) ^ 2 := by
        field_simp
        nlinarith [Real.sin_sq_add_cos_sq t]
      show HasDerivAt (fun t => -Real.sin t / (1 - Real.cos t)) ((1 - Real.cos t)⁻¹) t
      rw [e]
      exact h3
    · have h3 := h2.fun_inv hd
      have e : -Real.sin t * ((1 - Real.cos t)⁻¹) ^ 2 = -Real.sin t / (1 - Real.cos t) ^ 2 := by
        field_simp
      show HasDerivAt (fun t => (1 - Real.cos t)⁻¹) (-Real.sin t * ((1 - Real.cos t)⁻¹) ^ 2) t
      rw [e]
      exact h3
    · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-Real.sin 0 * ((1 - Real.cos t)⁻¹) ^ 2) t
      rw [Real.sin_zero, neg_zero, zero_mul]
      exact hasDerivAt_const t 0
  obtain ⟨q, hq, -, -, -, hξ, -, -⟩ := h 0 1 p one_pos hp
  have hcont : ContinuousAt q.ξ 0 := (hq 0 (mem_univ 0)).2.2.2.1.continuousAt
  have hev : ∀ᶠ t in nhds (0 : ℝ), q.ξ t < q.ξ 0 + 1 :=
    (tendsto_order.1 hcont).2 (q.ξ 0 + 1) (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |q.ξ 0| + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg (q.ξ 0)]
  have hMq : q.ξ 0 + 1 ≤ M := by rw [hM]; linarith [le_abs_self (q.ξ 0)]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (δ / 2) (1 / (2 * M)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min (by linarith) (by positivity)
  have ht1 : t ≤ δ / 2 := by rw [ht]; exact min_le_left _ _
  have ht2 : t ≤ 1 / (2 * M) := by rw [ht]; exact min_le_right _ _
  have ht3 : t * (2 * M) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at ht2
  have ht4 : t < 1 := by nlinarith
  have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht4⟩
  have hb := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith)
  rw [← hξ hmem, hpdef] at hb
  have hb' : (1 - Real.cos t)⁻¹ < M := lt_of_lt_of_le hb hMq
  have hpos := hne t hmem
  have h5 : 1 < M * (1 - Real.cos t) := by
    have := mul_lt_mul_of_pos_right hb' hpos
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  have h6 : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  nlinarith

end OMA.Fab

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact OMA.Fab.not_cc (h.mp OMA.Fab.qc)
