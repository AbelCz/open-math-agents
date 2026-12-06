import OMAStatements.S_mo_380801

-- Problem: The Cauchy Transform, and the convergence of the Fourier-Stieltjes transforms of a sequence of measures
-- Upstream: formal-conjectures statements/mo-380801.lean:0 (declaration OMA.S_mo_380801.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter Topology Finset Real OMA.S_mo_380801

lemma son_sin_tele (θ : ℝ) (a b : ℕ) (hab : a ≤ b) :
    2 * Real.sin (θ / 2) * ∑ k ∈ Ico a b, Real.sin (k * θ)
      = Real.cos ((a - 1 / 2) * θ) - Real.cos ((b - 1 / 2) * θ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb, mul_add, ih]
    have key : ∀ x y : ℝ, 2 * Real.sin y * Real.sin (x + y) = Real.cos x - Real.cos (x + 2 * y) := by
      intro x y
      rw [Real.cos_add x (2*y), Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      have := Real.sin_sq_add_cos_sq y
      linear_combination (2 * Real.cos x) * this
    have h1 : ((b : ℝ) + 1 - 1 / 2) * θ = (b - 1 / 2) * θ + 2 * (θ / 2) := by ring
    have h2 : (b : ℝ) * θ = (b - 1 / 2) * θ + θ / 2 := by ring
    push_cast
    rw [h1, h2]
    have := key ((b - 1 / 2) * θ) (θ / 2)
    linarith

lemma son_sin_block (θ : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ π) (a b : ℕ) (hab : a ≤ b) :
    |∑ k ∈ Ico a b, Real.sin (k * θ)| ≤ π / θ := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 := son_sin_tele θ a b hab
  have h2 : θ / π ≤ Real.sin (θ / 2) := by
    have := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have e : 2 / π * (θ / 2) = θ / π := by field_simp
    linarith
  have h3 : |2 * Real.sin (θ / 2) * ∑ k ∈ Ico a b, Real.sin (k * θ)| ≤ 2 := by
    rw [h1]
    have := Real.abs_cos_le_one ((a - 1/2) * θ)
    have := Real.abs_cos_le_one ((b - 1/2) * θ)
    calc _ ≤ |Real.cos ((a - 1 / 2) * θ)| + |Real.cos ((b - 1 / 2) * θ)| := abs_sub _ _
      _ ≤ 2 := by linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin (θ / 2))] at h3
  have h4 : |∑ k ∈ Ico a b, Real.sin (k * θ)| ≤ 1 / Real.sin (θ / 2) := by
    rw [le_div_iff₀ hs]; linarith
  refine h4.trans ?_
  rw [div_le_div_iff₀ hs hθ]
  have : θ ≤ π * Real.sin (θ / 2) := by
    have := (div_le_iff₀ Real.pi_pos).mp h2
    linarith
  linarith

lemma son_abel (w s : ℕ → ℝ) (a : ℕ) (B : ℝ)
    (hw : ∀ k, a ≤ k → w (k + 1) ≤ w k) (hw0 : ∀ k, 0 ≤ w k)
    (hT : ∀ j, a ≤ j → |∑ k ∈ Ico a j, s k| ≤ B) :
    ∀ c, a ≤ c →
      |∑ k ∈ Ico a (c + 1), w k * s k - w c * ∑ k ∈ Ico a (c + 1), s k| ≤ B * (w a - w c) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    have e : ∑ k ∈ Ico a (c + 1 + 1), w k * s k - w (c + 1) * ∑ k ∈ Ico a (c + 1 + 1), s k
        = (∑ k ∈ Ico a (c + 1), w k * s k - w c * ∑ k ∈ Ico a (c + 1), s k)
          + (w c - w (c + 1)) * ∑ k ∈ Ico a (c + 1), s k := by
      have e1 : ∑ k ∈ Ico a (c + 1 + 1), w k * s k
          = ∑ k ∈ Ico a (c + 1), w k * s k + w (c + 1) * s (c + 1) :=
        Finset.sum_Ico_succ_top (by omega) _
      have e2 : ∑ k ∈ Ico a (c + 1 + 1), s k = ∑ k ∈ Ico a (c + 1), s k + s (c + 1) :=
        Finset.sum_Ico_succ_top (by omega) _
      rw [e1, e2]
      ring
    rw [e]
    have h1 := hT (c + 1) (by omega)
    have h2 : 0 ≤ w c - w (c + 1) := by linarith [hw c hc]
    calc _ ≤ |∑ k ∈ Ico a (c + 1), w k * s k - w c * ∑ k ∈ Ico a (c + 1), s k|
          + |(w c - w (c + 1)) * ∑ k ∈ Ico a (c + 1), s k| := abs_add_le _ _
      _ ≤ B * (w a - w c) + (w c - w (c + 1)) * B := by
        rw [abs_mul, abs_of_nonneg h2]
        gcongr
      _ = B * (w a - w (c + 1)) := by ring

lemma son_sine_sum_pos (θ : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ π) (N : ℕ) :
    |∑ k ∈ Ico 1 (N + 1), Real.sin (k * θ) / k| ≤ 1 + π := by
  set M := ⌊1 / θ⌋₊ with hM
  have hM1 : (M : ℝ) ≤ 1 / θ := Nat.floor_le (by positivity)
  have hM2 : 1 / θ < M + 1 := Nat.lt_floor_add_one _
  have hMθ : (M : ℝ) * θ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hM1 hθ.le
    rwa [one_div, inv_mul_cancel₀ hθ.ne'] at this
  -- small part
  have small : ∀ n, n ≤ M → |∑ k ∈ Ico 1 (n + 1), Real.sin (k * θ) / k| ≤ 1 := by
    intro n hn
    calc |∑ k ∈ Ico 1 (n + 1), Real.sin (k * θ) / k|
        ≤ ∑ k ∈ Ico 1 (n + 1), |Real.sin (k * θ) / k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 1 (n + 1), θ := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
        have h := Real.abs_sin_le_abs (x := k * θ)
        rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ k * θ)] at h
        linarith [mul_comm θ (k : ℝ)]
      _ = n * θ := by simp
      _ ≤ M * θ := by gcongr
      _ ≤ 1 := hMθ
  by_cases hN : N ≤ M
  · exact (small N hN).trans (by linarith [Real.pi_pos])
  · rw [not_le] at hN
    have hsplit : ∑ k ∈ Ico 1 (N + 1), Real.sin (k * θ) / k
        = ∑ k ∈ Ico 1 (M + 1), Real.sin (k * θ) / k + ∑ k ∈ Ico (M + 1) (N + 1), Real.sin (k * θ) / k :=
      (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have hB : ∀ j, M + 1 ≤ j → |∑ k ∈ Ico (M + 1) j, Real.sin (k * θ)| ≤ π / θ :=
      fun j hj => son_sin_block θ hθ hθ' _ _ hj
    have hab := son_abel (fun k => 1 / (k : ℝ)) (fun k => Real.sin (k * θ)) (M + 1) (π / θ)
      (by
        intro k hk
        have : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        simp only [Nat.cast_add, Nat.cast_one]
        exact one_div_le_one_div_of_le this (by linarith))
      (fun k => by positivity) hB N (by omega)
    simp only [one_div] at hab
    have hw : (π / θ) * ((↑(M + 1) : ℝ))⁻¹ ≤ π := by
      have hpos : (0:ℝ) < M + 1 := by positivity
      have h1 : 1 < (M + 1) * θ := by
        have := hM2
        rwa [div_lt_iff₀ hθ] at this
      rw [Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hsum : |∑ k ∈ Ico (M + 1) (N + 1), Real.sin (k * θ) / k| ≤ π := by
      have e : ∑ k ∈ Ico (M + 1) (N + 1), Real.sin (k * θ) / k
          = ∑ k ∈ Ico (M + 1) (N + 1), (k : ℝ)⁻¹ * Real.sin (k * θ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      rw [e]
      have hT := hB (N + 1) (by omega)
      have h1 : |(↑N : ℝ)⁻¹ * ∑ k ∈ Ico (M + 1) (N + 1), Real.sin (k * θ)|
          ≤ (↑N : ℝ)⁻¹ * (π / θ) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
        gcongr
      have h2 := abs_add_le (∑ x ∈ Ico (M + 1) (N + 1), (↑x : ℝ)⁻¹ * Real.sin (↑x * θ) - (↑N : ℝ)⁻¹ * ∑ k ∈ Ico (M + 1) (N + 1), Real.sin (↑k * θ)) ((↑N : ℝ)⁻¹ * ∑ k ∈ Ico (M + 1) (N + 1), Real.sin (↑k * θ))
      rw [sub_add_cancel] at h2
      have h3 : π / θ * ((↑(M + 1) : ℝ)⁻¹ - (↑N : ℝ)⁻¹) + (↑N : ℝ)⁻¹ * (π / θ)
          = π / θ * ((↑(M + 1) : ℝ))⁻¹ := by ring
      linarith
    rw [hsplit]
    calc _ ≤ |∑ k ∈ Ico 1 (M + 1), Real.sin (k * θ) / k| + |∑ k ∈ Ico (M + 1) (N + 1), Real.sin (k * θ) / k| := abs_add_le _ _
      _ ≤ 1 + π := by gcongr; exact small M le_rfl

lemma son_sine_sum (θ : ℝ) (N : ℕ) :
    |∑ k ∈ Ico 1 (N + 1), Real.sin (k * θ) / k| ≤ 1 + π := by
  set n : ℤ := ⌊θ / (2 * π)⌋ with hn
  set θ' : ℝ := θ - n * (2 * π) with hθ'
  have h2π : 0 < 2 * π := by positivity
  have hθ0 : 0 ≤ θ' := by
    have := Int.floor_le (θ / (2 * π))
    rw [le_div_iff₀ h2π] at this
    linarith
  have hθ1 : θ' < 2 * π := by
    have := Int.lt_floor_add_one (θ / (2 * π))
    rw [div_lt_iff₀ h2π] at this
    linarith
  have hsin : ∀ k : ℕ, Real.sin (k * θ) = Real.sin (k * θ') := by
    intro k
    have : (k : ℝ) * θ = k * θ' + ((k * n : ℤ) : ℝ) * (2 * π) := by
      rw [hθ']; push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  simp only [hsin]
  rcases eq_or_lt_of_le hθ0 with h0 | hpos
  · rw [← h0]; simp; positivity
  · by_cases hle : θ' ≤ π
    · exact son_sine_sum_pos θ' hpos hle N
    · rw [not_le] at hle
      have := son_sine_sum_pos (2 * π - θ') (by linarith) (by linarith) N
      have e : ∀ k : ℕ, Real.sin (k * θ') / k = -(Real.sin (k * (2 * π - θ')) / k) := by
        intro k
        have : (k : ℝ) * θ' = k * (2 * π) - k * (2 * π - θ') := by ring
        rw [this, Real.sin_nat_mul_two_pi_sub]
        ring
      simp only [e, Finset.sum_neg_distrib, abs_neg]
      exact this

noncomputable def sonA (n : ℕ) : ℝ := 1 / ((Nat.log 2 n : ℝ) + 1)

lemma son_block (K : ℕ) :
    1 / (2 * ((K : ℝ) + 1)) ≤ ∑ n ∈ Ico (2 ^ K) (2 ^ (K + 1)), sonA n / n := by
  have h : ∀ n ∈ Ico (2 ^ K) (2 ^ (K + 1)), 1 / (((K : ℝ) + 1) * 2 ^ (K + 1)) ≤ sonA n / n := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hlog : Nat.log 2 n = K := by
      have hpow : 0 < 2 ^ K := by positivity
      have hn1 : n ≠ 0 := by omega
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hn1⟩)]
      exact ⟨hn.1, hn.2⟩
    have hn0 : (0:ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le (by positivity) hn.1
      exact_mod_cast this
    have hn2 : (n : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast hn.2.le
    unfold sonA
    rw [hlog, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [show (0:ℝ) ≤ K by positivity]
  calc 1 / (2 * ((K : ℝ) + 1))
      = (2 ^ K : ℕ) * (1 / (((K : ℝ) + 1) * 2 ^ (K + 1))) := by
        push_cast; field_simp; ring
    _ = ∑ n ∈ Ico (2 ^ K) (2 ^ (K + 1)), 1 / (((K : ℝ) + 1) * 2 ^ (K + 1)) := by
        rw [Finset.sum_const, Nat.card_Ico]
        have : 2 ^ (K + 1) - 2 ^ K = 2 ^ K := by rw [pow_succ]; omega
        rw [this]; simp
    _ ≤ _ := Finset.sum_le_sum h

lemma son_dyadic (K : ℕ) :
    (1 / 2) * ∑ k ∈ range K, 1 / ((k : ℝ) + 1) ≤ ∑ n ∈ Ico 1 (2 ^ K), sonA n / n := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : ∑ n ∈ Ico 1 (2 ^ (K + 1)), sonA n / n
        = ∑ n ∈ Ico 1 (2 ^ K), sonA n / n + ∑ n ∈ Ico (2 ^ K) (2 ^ (K + 1)), sonA n / n :=
      (Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by norm_num) (by omega))).symm
    rw [hsplit, Finset.sum_range_succ, mul_add]
    have := son_block K
    have e : 1 / 2 * (1 / ((K : ℝ) + 1)) = 1 / (2 * ((K : ℝ) + 1)) := by field_simp
    linarith
lemma son_char_add (a b : ℤ) (t : ℝ) : char (a + b) t = char a t * char b t := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma son_char_zero (t : ℝ) : char 0 t = 1 := by simp [char]

lemma son_char_pow (n : ℤ) (k : ℕ) (t : ℝ) : char n t ^ k = char (k * n) t := by
  unfold char
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma son_char_norm (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  unfold char
  have : -(2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ)) * Complex.I = ((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma son_char_cont (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

lemma son_char_integral (k : ℤ) : ∫ t in (0 : ℝ)..1, char k t = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [son_char_zero]
  · rw [if_neg hk]
    have hc : (-(2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, this, Complex.I_ne_zero]
    have h1 : ∀ t : ℝ, char k t = Complex.exp ((-(2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I) * (t : ℂ)) := by
      intro t; unfold char; congr 1; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp ((-(2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I) * ((1:ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-k)
      rw [← this]; congr 1; push_cast; ring
    rw [h2]; simp

lemma son_geom (g u : ℝ → ℂ) (hg : Continuous g) (hu : Continuous u) (G r : ℝ) (hr : r < 1)
    (hG : ∀ t, ‖g t‖ ≤ G) (hur : ∀ t, ‖u t‖ ≤ r) :
    HasSum (fun k : ℕ => ∫ t in (0 : ℝ)..1, g t * u t ^ k)
      (∫ t in (0 : ℝ)..1, g t / (1 - u t)) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hur 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => G * r ^ k) ?_ ?_ ?_ ?_ ?_
  · intro k
    exact ((hg.mul (hu.pow k)).aestronglyMeasurable)
  · intro k
    refine Filter.Eventually.of_forall (fun t _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact hG t
    · exact hur t
  · refine Filter.Eventually.of_forall (fun t _ => ?_)
    exact (summable_geometric_of_lt_one hr0 hr).mul_left G
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun t _ => ?_)
    have h1 : ‖u t‖ < 1 := lt_of_le_of_lt (hur t) hr
    have := (hasSum_geometric_of_norm_lt_one h1).mul_left (g t)
    simpa [div_eq_mul_inv] using this

lemma son_inside (z : ℂ) (hz : ‖z‖ < 1) (j : ℤ) :
    ∫ t in (0 : ℝ)..1, char (-j) t / (1 - char 1 t * z)
      = if 0 ≤ j then z ^ j.toNat else 0 := by
  have hs := son_geom (char (-j)) (fun t => char 1 t * z) (son_char_cont _)
    ((son_char_cont 1).mul continuous_const) 1 ‖z‖ hz (fun t => (son_char_norm _ _).le)
    (fun t => by rw [norm_mul, son_char_norm, one_mul])
  have hterm : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, char (-j) t * (char 1 t * z) ^ k
      = if (k : ℤ) = j then z ^ k else 0 := by
    intro k
    have : ∀ t, char (-j) t * (char 1 t * z) ^ k = z ^ k * char (-j + (k * 1 : ℤ)) t := by
      intro t
      rw [mul_pow, son_char_pow, son_char_add]
      ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, son_char_integral]
    by_cases h : (k : ℤ) = j
    · have : -j + (k : ℤ) = 0 := by omega
      simp [h, this]
    · have : ¬ (-j + (k : ℤ) = 0) := by omega
      simp [h, this]
  simp_rw [hterm] at hs
  by_cases hj : 0 ≤ j
  · rw [if_pos hj]
    have h2 : HasSum (fun k : ℕ => if k = j.toNat then z ^ j.toNat else 0) (z ^ j.toNat) :=
      hasSum_ite_eq _ _
    have h3 : (fun k : ℕ => if (k : ℤ) = j then z ^ k else 0)
        = fun k : ℕ => if k = j.toNat then z ^ j.toNat else 0 := by
      funext k
      by_cases h : k = j.toNat
      · subst h; simp [Int.toNat_of_nonneg hj]
      · have : (k : ℤ) ≠ j := by omega
        simp [h, this]
    rw [h3] at hs
    exact hs.unique h2
  · rw [if_neg hj]
    have h3 : (fun k : ℕ => if (k : ℤ) = j then z ^ k else 0) = fun _ => 0 := by
      funext k
      have : (k : ℤ) ≠ j := by omega
      simp [this]
    rw [h3] at hs
    exact hs.unique hasSum_zero

lemma son_outside (z : ℂ) (hz : 1 < ‖z‖) (j : ℤ) :
    ∫ t in (0 : ℝ)..1, char (-j) t / (1 - char 1 t * z)
      = if j < 0 then -(z⁻¹) ^ (-j).toNat else 0 := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hzi : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  set u : ℝ → ℂ := fun t => char (-1) t * z⁻¹ with hu
  have hunorm : ∀ t, ‖u t‖ = ‖z⁻¹‖ := fun t => by
    simp only [hu]; rw [norm_mul, son_char_norm, one_mul]
  have hww : ∀ t, char 1 t * char (-1) t = 1 := fun t => by
    rw [← son_char_add]; simp [son_char_zero]
  have hpt : ∀ t, char (-j) t / (1 - char 1 t * z) = -(char (-j) t * u t) / (1 - u t) := by
    intro t
    have h1 : 1 - char 1 t * z ≠ 0 := by
      intro h
      have : char 1 t * z = 1 := by linear_combination -h
      have := congrArg norm this
      rw [norm_mul, son_char_norm, one_mul, norm_one] at this
      linarith
    have h2 : 1 - u t ≠ 0 := by
      intro h
      have : u t = 1 := by linear_combination -h
      have := congrArg norm this
      rw [hunorm, norm_one] at this
      linarith
    rw [div_eq_div_iff h1 h2]
    have : u t * (char 1 t * z) = 1 := by
      simp only [hu]
      calc char (-1) t * z⁻¹ * (char 1 t * z) = (char 1 t * char (-1) t) * (z * z⁻¹) := by ring
        _ = 1 := by rw [hww, mul_inv_cancel₀ hz0, one_mul]
    linear_combination (char (-j) t) * (this) * (-1)
  simp_rw [hpt]
  have hs := son_geom (fun t => -(char (-j) t * u t)) u
    (((son_char_cont _).mul ((son_char_cont _).mul continuous_const)).neg)
    ((son_char_cont _).mul continuous_const) ‖z⁻¹‖ ‖z⁻¹‖ hzi
    (fun t => by
      rw [norm_neg, norm_mul, son_char_norm, one_mul, hunorm])
    (fun t => (hunorm t).le)
  have hterm : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, (fun t => -(char (-j) t * u t)) t * u t ^ k
      = if (k : ℤ) + 1 = -j then -(z⁻¹) ^ (k + 1) else 0 := by
    intro k
    have : ∀ t, (fun t => -(char (-j) t * u t)) t * u t ^ k
        = -((z⁻¹) ^ (k + 1)) * char (-j + (((k + 1 : ℕ) : ℤ) * (-1))) t := by
      intro t
      simp only [hu]
      rw [son_char_add, show ((k + 1 : ℕ) : ℤ) * (-1) = ((k + 1 : ℕ) : ℤ) * (-1) from rfl,
        ← son_char_pow, mul_pow, pow_succ]
      ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, son_char_integral]
    by_cases h : (k : ℤ) + 1 = -j
    · have : -j + (((k + 1 : ℕ) : ℤ) * (-1)) = 0 := by push_cast; omega
      rw [if_pos this, if_pos h]; ring
    · have : ¬ (-j + (((k + 1 : ℕ) : ℤ) * (-1)) = 0) := by push_cast; omega
      rw [if_neg this, if_neg h]; ring
  simp_rw [hterm] at hs
  by_cases hj : j < 0
  · rw [if_pos hj]
    have h2 : HasSum (fun k : ℕ => if k = (-j).toNat - 1 then -(z⁻¹) ^ (-j).toNat else 0)
        (-(z⁻¹) ^ (-j).toNat) := hasSum_ite_eq _ _
    have h3 : (fun k : ℕ => if (k : ℤ) + 1 = -j then -(z⁻¹) ^ (k + 1) else 0)
        = fun k : ℕ => if k = (-j).toNat - 1 then -(z⁻¹) ^ (-j).toNat else 0 := by
      funext k
      by_cases h : (k : ℤ) + 1 = -j
      · have hk : k = (-j).toNat - 1 := by omega
        have hk2 : k + 1 = (-j).toNat := by omega
        rw [if_pos h, if_pos hk, hk2]
      · have hk : ¬ (k = (-j).toNat - 1) := by omega
        rw [if_neg h, if_neg hk]
    rw [h3] at hs
    exact hs.unique h2
  · rw [if_neg hj]
    have h3 : (fun k : ℕ => if (k : ℤ) + 1 = -j then -(z⁻¹) ^ (k + 1) else 0) = fun _ => 0 := by
      funext k
      have : ¬ ((k : ℤ) + 1 = -j) := by omega
      simp [this]
    rw [h3] at hs
    exact hs.unique hasSum_zero
noncomputable def sonC (n : ℤ) : ℂ :=
  if n = 0 then 0 else if 0 < n then (sonA n.natAbs : ℂ) else -(sonA n.natAbs : ℂ)

noncomputable def sonψ (j : ℤ) (t : ℝ) : ℂ := sonC j * char (-j) t

noncomputable def sonφ (m : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range m, (sonψ ((k : ℤ) + 1) t + sonψ (-((k : ℤ) + 1)) t)

lemma son_ψ_cont (j : ℤ) : Continuous (sonψ j) := by
  unfold sonψ; exact continuous_const.mul (son_char_cont _)

lemma son_φ_cont (m : ℕ) : Continuous (sonφ m) := by
  unfold sonφ
  refine continuous_finset_sum _ (fun k _ => ?_)
  exact (son_ψ_cont _).add (son_ψ_cont _)

lemma son_coeff_ψ (j n : ℤ) : coeff (sonψ j) n = if n = j then sonC j else 0 := by
  unfold coeff sonψ
  have : ∀ t, char n t * (sonC j * char (-j) t) = sonC j * char (n + -j) t := by
    intro t; rw [son_char_add]; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul, son_char_integral]
  by_cases h : n = j
  · have : n + -j = 0 := by omega
    rw [if_pos this, if_pos h]; ring
  · have : ¬ (n + -j = 0) := by omega
    rw [if_neg this, if_neg h]; ring

lemma son_coeff_φ (m : ℕ) (n : ℤ) :
    coeff (sonφ m) n = if n.natAbs ≤ m then sonC n else 0 := by
  have h1 : coeff (sonφ m) n = ∑ k ∈ range m, (coeff (sonψ ((k : ℤ) + 1)) n
      + coeff (sonψ (-((k : ℤ) + 1))) n) := by
    unfold coeff sonφ
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← intervalIntegral.integral_add]
      · simp_rw [mul_add]
      · exact ((son_char_cont n).mul (son_ψ_cont _)).intervalIntegrable _ _
      · exact ((son_char_cont n).mul (son_ψ_cont _)).intervalIntegrable _ _
    · intro k _
      exact ((son_char_cont n).mul ((son_ψ_cont _).add (son_ψ_cont _))).intervalIntegrable _ _
  rw [h1]
  simp_rw [son_coeff_ψ]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · -- negative
    set k0 := (-n - 1).toNat with hk0
    have hterm : ∀ k : ℕ, ((if n = (k : ℤ) + 1 then sonC ((k : ℤ) + 1) else 0)
        + (if n = -((k : ℤ) + 1) then sonC (-((k : ℤ) + 1)) else 0))
        = if k = k0 then sonC n else 0 := by
      intro k
      by_cases h : k = k0
      · have h' : n = -((k : ℤ) + 1) := by omega
        have h'' : ¬ (n = (k : ℤ) + 1) := by omega
        rw [if_neg h'', if_pos h', if_pos h, ← h']; ring
      · have h' : ¬ (n = -((k : ℤ) + 1)) := by omega
        have h'' : ¬ (n = (k : ℤ) + 1) := by omega
        rw [if_neg h'', if_neg h', if_neg h]; ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    have : k0 ∈ range m ↔ n.natAbs ≤ m := by
      rw [Finset.mem_range]; omega
    simp only [this]
  · subst hn
    have : ∀ k : ℕ, ((if (0:ℤ) = (k : ℤ) + 1 then sonC ((k : ℤ) + 1) else 0)
        + (if (0:ℤ) = -((k : ℤ) + 1) then sonC (-((k : ℤ) + 1)) else 0)) = 0 := by
      intro k
      have h1 : ¬ ((0:ℤ) = (k : ℤ) + 1) := by omega
      have h2 : ¬ ((0:ℤ) = -((k : ℤ) + 1)) := by omega
      rw [if_neg h1, if_neg h2]; ring
    simp_rw [this]
    simp [sonC]
  · set k0 := (n - 1).toNat with hk0
    have hterm : ∀ k : ℕ, ((if n = (k : ℤ) + 1 then sonC ((k : ℤ) + 1) else 0)
        + (if n = -((k : ℤ) + 1) then sonC (-((k : ℤ) + 1)) else 0))
        = if k = k0 then sonC n else 0 := by
      intro k
      by_cases h : k = k0
      · have h' : n = (k : ℤ) + 1 := by omega
        have h'' : ¬ (n = -((k : ℤ) + 1)) := by omega
        rw [if_neg h'', if_pos h', if_pos h, ← h']; ring
      · have h' : ¬ (n = (k : ℤ) + 1) := by omega
        have h'' : ¬ (n = -((k : ℤ) + 1)) := by omega
        rw [if_neg h'', if_neg h', if_neg h]; ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    have : k0 ∈ range m ↔ n.natAbs ≤ m := by
      rw [Finset.mem_range]; omega
    simp only [this]

lemma son_den_ne (z : ℂ) (hz : ‖z‖ ≠ 1) (t : ℝ) : 1 - char 1 t * z ≠ 0 := by
  intro h
  have : char 1 t * z = 1 := by linear_combination -h
  have := congrArg norm this
  rw [norm_mul, son_char_norm, one_mul, norm_one] at this
  exact hz this

lemma son_cauchy_gen (m : ℕ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    cauchyT 1 (sonφ m) z = ∑ k ∈ range m,
      (sonC ((k : ℤ) + 1) * (∫ t in (0 : ℝ)..1, char (-((k : ℤ) + 1)) t / (1 - char 1 t * z))
       + sonC (-((k : ℤ) + 1)) * (∫ t in (0 : ℝ)..1, char (-(-((k : ℤ) + 1))) t / (1 - char 1 t * z))) := by
  have hcont : Continuous (fun t : ℝ => (1 - char 1 t * z)⁻¹) :=
    Continuous.inv₀ (continuous_const.sub ((son_char_cont 1).mul continuous_const))
      (fun t => son_den_ne z hz t)
  have hint : ∀ j : ℤ, IntervalIntegrable (fun t : ℝ => char (-j) t / (1 - char 1 t * z)) volume 0 1 := by
    intro j
    have : Continuous (fun t : ℝ => char (-j) t * (1 - char 1 t * z)⁻¹) := (son_char_cont _).mul hcont
    simpa [div_eq_mul_inv] using this.intervalIntegrable 0 1
  unfold cauchyT sonφ sonψ
  simp only [Complex.ofReal_one, Complex.cpow_one]
  have : ∀ t : ℝ, (∑ k ∈ range m, (sonC ((k : ℤ) + 1) * char (-((k : ℤ) + 1)) t
      + sonC (-((k : ℤ) + 1)) * char (-(-((k : ℤ) + 1))) t)) / (1 - char 1 t * z)
      = ∑ k ∈ range m, (sonC ((k : ℤ) + 1) * (char (-((k : ℤ) + 1)) t / (1 - char 1 t * z))
      + sonC (-((k : ℤ) + 1)) * (char (-(-((k : ℤ) + 1))) t / (1 - char 1 t * z))) := by
    intro t
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [this]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · intro k _
    exact ((hint _).const_mul _).add ((hint _).const_mul _)

lemma son_cauchy_in (m : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    cauchyT 1 (sonφ m) z = ∑ k ∈ range m, sonC ((k : ℤ) + 1) * z ^ (k + 1) := by
  rw [son_cauchy_gen m z hz.ne]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [son_inside z hz, son_inside z hz]
  have h1 : (0:ℤ) ≤ (k : ℤ) + 1 := by omega
  have h2 : ¬ ((0:ℤ) ≤ -((k : ℤ) + 1)) := by omega
  have h3 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [if_pos h1, if_neg h2, h3]; ring

lemma son_cauchy_out (m : ℕ) (z : ℂ) (hz : 1 < ‖z‖) :
    cauchyT 1 (sonφ m) z = ∑ k ∈ range m, sonC (-((k : ℤ) + 1)) * (-(z⁻¹) ^ (k + 1)) := by
  rw [son_cauchy_gen m z hz.ne']
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [son_outside z hz, son_outside z hz]
  have h1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have h2 : -((k : ℤ) + 1) < 0 := by omega
  have h3 : (-(-((k : ℤ) + 1))).toNat = k + 1 := by omega
  rw [if_neg h1, if_pos h2, h3]; ring

lemma son_A_le (n : ℕ) : sonA n ≤ 1 := by
  unfold sonA
  rw [div_le_one (by positivity)]
  have : (0:ℝ) ≤ (Nat.log 2 n : ℝ) := by positivity
  linarith

lemma son_A_nonneg (n : ℕ) : 0 ≤ sonA n := by unfold sonA; positivity

lemma son_C_norm (n : ℤ) : ‖sonC n‖ ≤ 1 := by
  unfold sonC
  split_ifs
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg (son_A_nonneg _)]; exact son_A_le _
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (son_A_nonneg _)]; exact son_A_le _

lemma son_compact_in (K : Set ℂ) (hK : IsCompact K) (hKb : K ⊆ Metric.ball 0 1) :
    ∃ r : ℝ, r < 1 ∧ 0 ≤ r ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, by norm_num, le_rfl, by simp [h]⟩
  · obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
    refine ⟨‖z0‖, ?_, norm_nonneg _, fun z hz => hmax hz⟩
    have := hKb hz0
    simpa using this

lemma son_compact_out (K : Set ℂ) (hK : IsCompact K) (hKb : K ⊆ {z : ℂ | 1 < ‖z‖}) :
    ∃ r : ℝ, r < 1 ∧ 0 ≤ r ∧ ∀ z ∈ K, ‖z⁻¹‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, by norm_num, le_rfl, by simp [h]⟩
  · obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
    have h1 : 1 < ‖z0‖ := hKb hz0
    refine ⟨‖z0‖⁻¹, inv_lt_one_of_one_lt₀ h1, by positivity, fun z hz => ?_⟩
    rw [norm_inv]
    exact inv_anti₀ (by linarith) (hmin hz)

noncomputable def sonf (z : ℂ) : ℂ := ∑' k : ℕ, sonC ((k : ℤ) + 1) * z ^ (k + 1)
noncomputable def song (z : ℂ) : ℂ := ∑' k : ℕ, sonC (-((k : ℤ) + 1)) * (-(z⁻¹) ^ (k + 1))

lemma son_tendsto_in : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
    TendstoUniformlyOn (fun m z => cauchyT 1 (sonφ m) z) sonf atTop K := by
  intro K hK hKb
  obtain ⟨r, hr, hr0, hKr⟩ := son_compact_in K hK hKb
  have hsum : Summable (fun k : ℕ => r ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hr0 hr).mul_right r
  have h := tendstoUniformlyOn_tsum_nat (f := fun (k : ℕ) (z : ℂ) => sonC ((k : ℤ) + 1) * z ^ (k + 1))
    (u := fun k => r ^ (k + 1)) (s := K) hsum (by
      intro k z hz
      rw [norm_mul, norm_pow]
      calc ‖sonC ((k : ℤ) + 1)‖ * ‖z‖ ^ (k + 1) ≤ 1 * r ^ (k + 1) := by
            gcongr
            · exact son_C_norm _
            · exact hKr z hz
        _ = r ^ (k + 1) := one_mul _)
  refine h.congr (Filter.Eventually.of_forall (fun m z hz => ?_))
  exact (son_cauchy_in m z (by simpa using hKb hz)).symm

lemma son_tendsto_out : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
    TendstoUniformlyOn (fun m z => cauchyT 1 (sonφ m) z) song atTop K := by
  intro K hK hKb
  obtain ⟨r, hr, hr0, hKr⟩ := son_compact_out K hK hKb
  have hsum : Summable (fun k : ℕ => r ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hr0 hr).mul_right r
  have h := tendstoUniformlyOn_tsum_nat
    (f := fun (k : ℕ) (z : ℂ) => sonC (-((k : ℤ) + 1)) * (-(z⁻¹) ^ (k + 1)))
    (u := fun k => r ^ (k + 1)) (s := K) hsum (by
      intro k z hz
      rw [norm_mul, norm_neg, norm_pow]
      calc ‖sonC (-((k : ℤ) + 1))‖ * ‖z⁻¹‖ ^ (k + 1) ≤ 1 * r ^ (k + 1) := by
            gcongr
            · exact son_C_norm _
            · exact hKr z hz
        _ = r ^ (k + 1) := one_mul _)
  refine h.congr (Filter.Eventually.of_forall (fun m z hz => ?_))
  exact (son_cauchy_out m z (hKb hz)).symm
lemma son_sin_char (n : ℕ) (t : ℝ) :
    ((Real.sin (n * (2 * Real.pi * t)) / n : ℝ) : ℂ)
      = (1 / (2 * Complex.I * n)) * (char (-(n : ℤ)) t - char (n : ℤ) t) := by
  have e1 : char (-(n : ℤ)) t = Complex.exp ((n * (2 * Real.pi * t) : ℂ) * Complex.I) := by
    unfold char; congr 1; push_cast; ring
  have e2 : char (n : ℤ) t = Complex.exp (-(n * (2 * Real.pi * t) : ℂ) * Complex.I) := by
    unfold char; congr 1; push_cast; ring
  rw [e1, e2]
  have h2 := Complex.two_sin ((n : ℂ) * (2 * Real.pi * t))
  have h3 : ((Real.sin (n * (2 * Real.pi * t)) : ℝ) : ℂ) = Complex.sin ((n : ℂ) * (2 * Real.pi * t)) := by
    rw [Complex.ofReal_sin]; push_cast; rfl
  rw [Complex.ofReal_div, h3, Complex.ofReal_natCast]
  by_cases hn : (n : ℂ) = 0
  · simp [hn]
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have : Complex.exp (((n : ℂ) * (2 * Real.pi * t)) * Complex.I)
        - Complex.exp (-((n : ℂ) * (2 * Real.pi * t)) * Complex.I)
        = -(2 * Complex.sin ((n : ℂ) * (2 * Real.pi * t))) / Complex.I := by
      rw [h2]; field_simp; ring
    rw [this]
    field_simp
    rw [Complex.I_sq]; ring

lemma son_char_int (ν : Measure ℝ) (h : ℝ → ℂ) (hint : Integrable h ν) (m : ℤ) :
    Integrable (fun t => char m t * h t) ν :=
  hint.bdd_mul (son_char_cont m).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => (son_char_norm m t).le))

lemma son_pair (ν : Measure ℝ) (h : ℝ → ℂ) (hint : Integrable h ν)
    (hc : ∀ n : ℤ, sonC n = ∫ t, char n t * h t ∂ν) (N : ℕ) :
    ∑ n ∈ Ico 1 (N + 1), sonA n / n ≤ (1 + Real.pi) * ∫ t, ‖h t‖ ∂ν := by
  set S : ℝ → ℂ := fun t => ((∑ n ∈ Ico 1 (N + 1), Real.sin (n * (2 * Real.pi * t)) / n : ℝ) : ℂ) with hS
  have hterm : ∀ n ∈ Ico 1 (N + 1), ∫ t, ((Real.sin (n * (2 * Real.pi * t)) / n : ℝ) : ℂ) * h t ∂ν
      = Complex.I * ((sonA n / n : ℝ) : ℂ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    simp_rw [son_sin_char]
    have : ∀ t, (1 / (2 * Complex.I * n)) * (char (-(n : ℤ)) t - char (n : ℤ) t) * h t
        = (1 / (2 * Complex.I * n)) * (char (-(n : ℤ)) t * h t - char (n : ℤ) t * h t) := by
      intro t; ring
    simp_rw [this]
    rw [integral_const_mul, integral_sub (son_char_int ν h hint _) (son_char_int ν h hint _),
      ← hc, ← hc]
    have e1 : sonC (-(n : ℤ)) = -(sonA n : ℂ) := by
      unfold sonC
      have h1 : ¬ (-(n : ℤ) = 0) := by omega
      have h2 : ¬ (0 < -(n : ℤ)) := by omega
      rw [if_neg h1, if_neg h2, Int.natAbs_neg, Int.natAbs_natCast]
    have e2 : sonC (n : ℤ) = (sonA n : ℂ) := by
      unfold sonC
      have h1 : ¬ ((n : ℤ) = 0) := by omega
      have h2 : 0 < (n : ℤ) := by omega
      rw [if_neg h1, if_pos h2, Int.natAbs_natCast]
    rw [e1, e2]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
  have hint2 : ∀ n ∈ Ico 1 (N + 1), Integrable (fun t => ((Real.sin (n * (2 * Real.pi * t)) / n : ℝ) : ℂ) * h t) ν := by
    intro n _
    refine hint.bdd_mul (c := 1 / n) ?_ ?_
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      exact Real.abs_sin_le_one _
  have hsum : ∫ t, S t * h t ∂ν = Complex.I * ((∑ n ∈ Ico 1 (N + 1), sonA n / n : ℝ) : ℂ) := by
    simp only [hS, Complex.ofReal_sum, Finset.sum_mul]
    rw [integral_finsetSum _ hint2, Finset.sum_congr rfl hterm]
    push_cast
    rw [Finset.mul_sum]
  have hbound : ‖∫ t, S t * h t ∂ν‖ ≤ (1 + Real.pi) * ∫ t, ‖h t‖ ∂ν := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.norm.const_mul _) (Filter.Eventually.of_forall (fun t => ?_))
    rw [norm_mul]
    gcongr
    simp only [hS, Complex.norm_real, Real.norm_eq_abs]
    exact son_sine_sum _ N
  rw [hsum, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact (le_abs_self _).trans hbound
lemma son_C_norm_le (n : ℤ) : ‖sonC n‖ ≤ sonA n.natAbs := by
  unfold sonC
  split_ifs
  · simpa using son_A_nonneg _
  · rw [Complex.norm_real, Real.norm_of_nonneg (son_A_nonneg _)]
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (son_A_nonneg _)]

lemma son_hII : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖sonC n - coeff (sonφ m) n‖ ≤ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨2 ^ K, fun m hm n => ?_⟩
  rw [son_coeff_φ]
  split_ifs with h
  · simp [hε.le]
  · rw [sub_zero]
    refine (son_C_norm_le n).trans ?_
    have h1 : K ≤ Nat.log 2 n.natAbs := by
      apply Nat.le_log_of_pow_le (by norm_num)
      omega
    unfold sonA
    have : (K : ℝ) + 1 ≤ (Nat.log 2 n.natAbs : ℝ) + 1 := by
      have : (K : ℝ) ≤ (Nat.log 2 n.natAbs : ℝ) := by exact_mod_cast h1
      linarith
    calc 1 / ((Nat.log 2 n.natAbs : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) this
      _ ≤ ε := hK.le

lemma son_memLp (m : ℕ) : MemLp (sonφ m) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine MemLp.of_bound (son_φ_cont m).aestronglyMeasurable (2 * m) (Filter.Eventually.of_forall (fun t => ?_))
  unfold sonφ
  calc ‖∑ k ∈ range m, (sonψ ((k : ℤ) + 1) t + sonψ (-((k : ℤ) + 1)) t)‖
      ≤ ∑ k ∈ range m, ‖sonψ ((k : ℤ) + 1) t + sonψ (-((k : ℤ) + 1)) t‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range m, (2 : ℝ) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        refine (norm_add_le _ _).trans ?_
        have h1 : ∀ j : ℤ, ‖sonψ j t‖ ≤ 1 := fun j => by
          unfold sonψ; rw [norm_mul, son_char_norm, mul_one]; exact son_C_norm _
        linarith [h1 ((k : ℤ) + 1), h1 (-((k : ℤ) + 1))]
    _ = 2 * m := by simp [mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro hmain
  obtain ⟨ν, h, hν, hint, hc⟩ := hmain 1 2 sonφ sonC sonf song one_pos (by norm_num) son_memLp
    son_tendsto_in son_tendsto_out son_hII
  have hbd : ∀ K : ℕ, (1 / 2 : ℝ) * ∑ k ∈ range K, 1 / ((k : ℝ) + 1) ≤ (1 + Real.pi) * ∫ t, ‖h t‖ ∂ν := by
    intro K
    refine (son_dyadic K).trans ?_
    have := son_pair ν h hint hc (2 ^ K - 1)
    have e : 2 ^ K - 1 + 1 = 2 ^ K := Nat.sub_add_cancel Nat.one_le_two_pow
    rwa [e] at this
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop (2 * ((1 + Real.pi) * ∫ t, ‖h t‖ ∂ν))).exists
  have := hbd K
  have h1 : ∑ k ∈ range K, 1 / ((k : ℝ) + 1) = ∑ i ∈ range K, 1 / ((i : ℝ) + 1) := rfl
  linarith
