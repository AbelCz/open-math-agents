import OMAStatements.S_mo_376078

theorem logfacts : (1:ℝ) < Real.log 2 * 2 ∧ (0.69:ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E)
      (h1 : 0 < η) (h2 : η ≤ 1 / 4) (h3 : η ≤ ε / 8) (h4 : 0 < ε) (h5 : ε ≤ 1)
      (h6 : 0 < d) (h7 : d ≤ 1 / 2) (h8 : η ^ (2 * α + 2) < d) (h9 : d ≤ η ^ (2 * α))
      (hT1 : ∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖)
      (hT2 : ∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖)
      (hTU : ∀ w, ‖T w‖ ≤ 2 * ‖U w‖)
      (e1 : |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α))
      (e2 : ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α))
      (e3 : ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α)) :
      (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε) := by
  set A : ℝ := η ^ (2 * α) with hA
  have hApos : 0 < A := by positivity
  have hAd : η ^ 2 * A < d := by
    have : η ^ (2 * α + 2) = η ^ 2 * A := by rw [hA, pow_add]; ring
    linarith
  set L : ℝ := (1 + η ^ 2) ^ α with hL
  have hL1 : 1 ≤ L := one_le_pow₀ (by nlinarith)
  -- size of T (x - y)
  have hT3 : ‖T (y - y₀)‖ ≤ 2 * (η ^ 4 * A) := by
    calc ‖T (y - y₀)‖ ≤ 2 * ‖U (y - y₀)‖ := hTU _
      _ ≤ 2 * (η ^ 4 * A) := by linarith
  have hsplit : T (x - y) = T (x₀ - y₀) + T (x - x₀) - T (y - y₀) := by
    rw [← map_add, ← map_sub]; congr 1; abel
  have hlow : d - (η ^ 6 * A + η ^ 4 * A + 2 * (η ^ 4 * A)) ≤ ‖T (x - y)‖ := by
    have : ‖T (x₀ - y₀)‖ ≤ ‖T (x - y)‖ + ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := by
      calc ‖T (x₀ - y₀)‖ = ‖T (x - y) - T (x - x₀) + T (y - y₀)‖ := by
            rw [hsplit]; congr 1; abel
        _ ≤ ‖T (x - y) - T (x - x₀)‖ + ‖T (y - y₀)‖ := norm_add_le _ _
        _ ≤ ‖T (x - y)‖ + ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := by
            have := norm_sub_le (T (x - y)) (T (x - x₀)); linarith
    have := (abs_le.mp e1).1
    linarith
  have hup : ‖T (x - y)‖ ≤ d + (η ^ 6 * A + η ^ 4 * A + 2 * (η ^ 4 * A)) := by
    have : ‖T (x - y)‖ ≤ ‖T (x₀ - y₀)‖ + ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := by
      rw [hsplit]
      calc ‖T (x₀ - y₀) + T (x - x₀) - T (y - y₀)‖ ≤ ‖T (x₀ - y₀) + T (x - x₀)‖ + ‖T (y - y₀)‖ := norm_sub_le _ _
        _ ≤ _ := by have := norm_add_le (T (x₀ - y₀)) (T (x - x₀)); linarith
    have := (abs_le.mp e1).2
    linarith
  have hs : η ^ 6 * A + η ^ 4 * A + 2 * (η ^ 4 * A) ≤ 4 * η ^ 2 * d := by
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have hη6 : η ^ 6 ≤ η ^ 4 := by
      have : η ^ 6 = η ^ 4 * η ^ 2 := by ring
      rw [this]; nlinarith [pow_pos h1 4]
    have hη4 : η ^ 4 ≤ η ^ 2 := by
      have : η ^ 4 = η ^ 2 * η ^ 2 := by ring
      rw [this]; nlinarith [pow_pos h1 2]
    have hη4' : η ^ 4 * A ≤ η ^ 2 * (η ^ 2 * A) := by
      have : η ^ 4 = η ^ 2 * η ^ 2 := by ring
      rw [this]; ring_nf; exact le_refl _
    have : η ^ 2 * A ≥ 0 := by positivity
    nlinarith [pow_pos h1 2, mul_le_mul_of_nonneg_right hη6 hApos.le,
      mul_le_mul_of_nonneg_right hη4 hApos.le]
  have hη2 : η ^ 2 ≤ η / 4 := by nlinarith
  set t : ℝ := ‖T (x - y)‖ with ht
  have ht1 : (1 - 4 * η ^ 2) * d ≤ t := by nlinarith
  have ht2 : t ≤ (1 + 4 * η ^ 2) * d := by nlinarith
  have hxy1 : ‖x - y‖ ≤ L * t := hT2 _
  have hxy2 : t ≤ L * ‖x - y‖ := hT1 _
  have hLpos : 0 < L := by linarith
  -- logs
  set ℓ : ℝ := - Real.log d with hℓ
  obtain ⟨hl1, hl2⟩ := logfacts
  have hℓ1 : Real.log 2 ≤ ℓ := by
    have : Real.log d ≤ Real.log (1 / 2) := Real.log_le_log h6 h7
    rw [one_div, Real.log_inv] at this
    linarith
  have hlogη : Real.log η ≤ - (2 * Real.log 2) := by
    have : Real.log η ≤ Real.log (1 / 4) := Real.log_le_log h1 (by linarith)
    have h4' : (1/4 : ℝ) = (2 ^ 2)⁻¹ := by norm_num
    rw [h4', Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  have hℓ2 : (α : ℝ) * (4 * Real.log 2) ≤ ℓ := by
    have : Real.log d ≤ Real.log (η ^ (2 * α)) := Real.log_le_log h6 h9
    rw [Real.log_pow] at this
    push_cast at this
    have hα : (0:ℝ) ≤ α := Nat.cast_nonneg α
    nlinarith
  have hlogL : Real.log L ≤ α * η ^ 2 := by
    rw [hL, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + η ^ 2)
    have hα : (0:ℝ) ≤ α := Nat.cast_nonneg α
    nlinarith
  have hlog4 : Real.log (1 + 4 * η ^ 2) ≤ 4 * η ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 4 * η ^ 2)
    linarith
  have hα : (0:ℝ) ≤ α := Nat.cast_nonneg α
  have hεℓ : α * η ^ 2 + 4 * η ^ 2 ≤ ε * ℓ := by
    have hℓ3 : 0.69 + α * 2.76 ≤ 2 * ℓ := by nlinarith
    have b1 : 8 * η * (0.69 + α * 2.76) ≤ 8 * η * (2 * ℓ) :=
      mul_le_mul_of_nonneg_left hℓ3 (by linarith)
    have b2 : 8 * η * (2 * ℓ) ≤ ε * (2 * ℓ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have a1 : α * η ^ 2 ≤ α * (η / 4) := mul_le_mul_of_nonneg_left hη2 hα
    have a2 : 0 ≤ α * η := by positivity
    linarith
  have hdpow1 : d ^ (-ε) = Real.exp (ε * ℓ) := by
    rw [Real.rpow_def_of_pos h6, hℓ]; ring_nf
  have hdpow2 : d ^ ε = Real.exp (-(ε * ℓ)) := by
    rw [Real.rpow_def_of_pos h6, hℓ]; ring_nf
  constructor
  · -- lower bound
    have hLexp : L ≤ Real.exp (α * η ^ 2) := by
      have : Real.log L ≤ α * η ^ 2 := hlogL
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ _ := Real.exp_le_exp.mpr this
    have hprod : d ^ ε * L ≤ 1 := by
      rw [hdpow2]
      calc Real.exp (-(ε * ℓ)) * L ≤ Real.exp (-(ε * ℓ)) * Real.exp (α * η ^ 2) :=
            mul_le_mul_of_nonneg_left hLexp (Real.exp_pos _).le
        _ = Real.exp (α * η ^ 2 - ε * ℓ) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := by rw [Real.exp_le_one_iff]; have := sq_nonneg η; linarith
    have hd0 : 0 < d ^ ε := Real.rpow_pos_of_pos h6 ε
    have hε1 : (1 - ε) * (d ^ ε * L) ≤ 1 - 4 * η ^ 2 := by
      have : (1 - ε) * (d ^ ε * L) ≤ (1 - ε) * 1 :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      nlinarith
    rw [le_div_iff₀ h6]
    have hxy : (1 - 4 * η ^ 2) * d ≤ L * ‖x - y‖ := le_trans ht1 hxy2
    have : (1 - ε) * d ^ ε * d * L ≤ L * ‖x - y‖ := by
      calc (1 - ε) * d ^ ε * d * L = ((1 - ε) * (d ^ ε * L)) * d := by ring
        _ ≤ (1 - 4 * η ^ 2) * d := mul_le_mul_of_nonneg_right hε1 h6.le
        _ ≤ _ := hxy
    nlinarith
  · -- upper bound
    rw [div_le_iff₀ h6, hdpow1]
    have hexp : L * (1 + 4 * η ^ 2) ≤ Real.exp (ε * ℓ) := by
      have hpos : 0 < L * (1 + 4 * η ^ 2) := by positivity
      calc L * (1 + 4 * η ^ 2) = Real.exp (Real.log (L * (1 + 4 * η ^ 2))) := (Real.exp_log hpos).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [Real.log_mul hLpos.ne' (by positivity)]
          linarith
    calc ‖x - y‖ ≤ L * t := hxy1
      _ ≤ L * ((1 + 4 * η ^ 2) * d) := mul_le_mul_of_nonneg_left ht2 hLpos.le
      _ = (L * (1 + 4 * η ^ 2)) * d := by ring
      _ ≤ Real.exp (ε * ℓ) * d := mul_le_mul_of_nonneg_right hexp h6.le

theorem part1 : ∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ε < 1 →
      ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε := by
  intro η ε h0 h1 he0 he1
  obtain ⟨α, hαge⟩ : ∃ α : ℕ, 3 / (2 * η) ≤ α := ⟨_, Nat.le_ceil _⟩
  have h2αη : 3 ≤ 2 * (α : ℝ) * η := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * η)).mp hαge
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = η ^ (2 * α + 1) := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; positivity
  have hd1 : η ^ (2 * α + 2) < d := by
    rw [hd]
    exact pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  have hd2 : d ≤ η ^ (2 * α) := by
    rw [hd]
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)
  refine ⟨d, α, fun k => if k = α then d else 0, 0, hdpos, hd1, hd2, ?_, ?_, ?_, ?_⟩
  · apply tendsto_atTop_of_eventually_const (i₀ := α + 1)
    intro k hk
    have h1' : k ≠ α := by omega
    have h2' : α + 1 ≠ α := by omega
    simp only [h1', h2', if_false]
  · intro k
    by_cases hk : k = α
    · subst hk
      simp only [if_true, zero_sub, abs_neg]
      rw [abs_of_pos hdpos, hd]
      have e : (η ^ (2 * k + 1) : ℝ) = η ^ ((2 * k + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [e]
      apply Real.rpow_le_rpow_of_exponent_ge h0 h1.le
      push_cast
      nlinarith
    · simp only [hk, if_false, sub_zero, abs_zero]
      positivity
  · intro k hk1 hk2
    have hkα : k = α := by
      have a1 : 2 * α + 1 < 2 * k + 2 := by
        by_contra hcon
        have : η ^ (2 * α + 1) ≤ η ^ (2 * k + 2) := pow_le_pow_of_le_one h0.le h1.le (by omega)
        rw [hd] at hk1; linarith
      have a2 : 2 * k ≤ 2 * α + 1 := by
        by_contra hcon
        have : η ^ (2 * k) < η ^ (2 * α + 1) := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
        rw [hd] at hk2; linarith
      omega
    subst hkα
    simp only [if_true, abs_of_pos hdpos, div_self hdpos.ne']
    have hp : 1 ≤ (1 + η ^ 2) ^ k := one_le_pow₀ (by nlinarith)
    have hη3 : 0 < η ^ 3 := by positivity
    have hη3' : η ^ 3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
    constructor
    · rw [div_le_one (by linarith)]
      nlinarith
    · nlinarith
  · simp only [abs_zero, zero_div]
    have : 0 < d ^ ε := Real.rpow_pos_of_pos hdpos ε
    have : 0 < 1 - ε := by linarith
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  refine ⟨part1, ?_⟩
  intro E _ _ η ε d α T U x y x₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 hT1 hT2 hTU e1 e2 e3
  exact part2 E η ε d α T U x y x₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 hT1 hT2 hTU e1 e2 e3
