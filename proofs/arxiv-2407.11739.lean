import OMAStatements.S_arxiv_2407_11739
import Mathlib

-- Credit: @AbelCz
open OMA.S_arxiv_2407_11739

theorem grad_coord (d : ℕ) (φ φ' : ℝ → ℝ) (hd : ∀ t, HasDerivAt φ (φ' t) t) (v : Vec d) :
    gradient (fun w : Vec d => φ (w 0)) v = φ' (v 0) • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) := by
  have h1 : HasFDerivAt (fun w : Vec d => φ (w 0)) (φ' (v 0) • (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ)) v := by
    have := (hd (v 0)).comp_hasFDerivAt v (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ).hasFDerivAt
    exact this
  have h2 : HasGradientAt (fun w : Vec d => φ (w 0)) (φ' (v 0) • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have e : (InnerProductSpace.toDual ℝ (Vec d)) (φ' (v 0) • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) =
        φ' (v 0) • (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ) := by
      ext w
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [e]; exact h1
  exact h2.gradient

theorem build_props (d : ℕ) (φ φ' : ℝ → ℝ) (hd : ∀ t, HasDerivAt φ (φ' t) t) (hm : Monotone φ')
    (hl : ∀ s t, |φ' s - φ' t| ≤ |s - t|) (h0 : φ' 0 = 0) :
    Differentiable ℝ (fun w : Vec d => φ (w 0)) ∧ ConvexOn ℝ Set.univ (fun w : Vec d => φ (w 0)) ∧
    LipschitzWith 1 (gradient (fun w : Vec d => φ (w 0))) ∧
    (∀ y : Vec d, φ ((0 : Vec d) 0) ≤ φ (y 0)) := by
  have hφd : Differentiable ℝ φ := fun t => (hd t).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hφd.comp (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ).differentiable
  · have hderiv : deriv φ = φ' := funext fun t => (hd t).deriv
    have hc : ConvexOn ℝ Set.univ φ := by
      apply MonotoneOn.convexOn_of_deriv convex_univ hφd.continuous.continuousOn
      · exact hφd.differentiableOn
      · rw [hderiv]; exact fun a _ b _ hab => hm hab
    have := hc.comp_linearMap (g := (EuclideanSpace.proj (0 : Fin (d + 1)) : Vec d →L[ℝ] ℝ).toLinearMap)
    rw [Set.preimage_univ] at this
    exact this
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [grad_coord d φ φ' hd, dist_eq_norm, NNReal.coe_one, one_mul]
    rw [← sub_smul, norm_smul]
    simp only [EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    refine (hl _ _).trans ?_
    have := PiLp.norm_apply_le (v - w) 0
    simpa using this
  · intro y
    simp only [PiLp.zero_apply]
    rcases lt_trichotomy (y 0) 0 with hlt | heq | hgt
    · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hφd.continuous.continuousOn
        (fun x _ => hd x)
      have : φ' c ≤ 0 := h0 ▸ hm hc.2.le
      have h2 : (φ 0 - φ (y 0)) / (0 - y 0) ≤ 0 := hcs ▸ this
      have h3 : 0 < 0 - y 0 := by linarith
      have := (div_le_iff₀ h3).1 h2
      linarith
    · rw [heq]
    · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hφd.continuous.continuousOn
        (fun x _ => hd x)
      have : 0 ≤ φ' c := h0 ▸ hm hc.1.le
      have h2 : 0 ≤ (φ (y 0) - φ 0) / (y 0 - 0) := hcs ▸ this
      have h3 : 0 < y 0 - 0 := by linarith
      have := (le_div_iff₀ h3).1 h2
      linarith

theorem iter_coord (d : ℕ) (φ φ' : ℝ → ℝ) (hd : ∀ t, HasDerivAt φ (φ' t) t) (h : ℝ) (t : ℝ) (n : ℕ) :
    (iterate (fun w : Vec d => φ (w 0)) h (EuclideanSpace.single 0 t) n) 0 =
      (fun a => a - h * φ' a)^[n] t := by
  unfold iterate
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [grad_coord d φ φ' hd]

theorem clamp_lip (δ s t : ℝ) :
    |max (-δ) (min s δ) - max (-δ) (min t δ)| ≤ |s - t| := by
  have h1 := neg_abs_le (s - t)
  have h2 := le_abs_self (s - t)
  simp only [max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem huber_main (d n : ℕ) (α h : ℝ) (hh : 0 < h) (hhα : h < α) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ f (iterate f h x n) - f minimizer := by
  set δ : ℝ := 1 / (2 * n * h + 1) with hδ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : 0 < 2 * (n : ℝ) * h + 1 := by positivity
  have hδpos : 0 < δ := by positivity
  have hδmul : δ * (2 * n * h + 1) = 1 := by rw [hδ]; field_simp
  set c : ℝ → ℝ := fun s => max (-δ) (min s δ) with hc
  have hcont : Continuous c := by rw [hc]; fun_prop
  set φ : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, c s with hφ
  have hd : ∀ t, HasDerivAt φ (c t) t := fun t => (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hm : Monotone c := fun a b hab => max_le_max le_rfl (min_le_min hab le_rfl)
  have hl : ∀ s t, |c s - c t| ≤ |s - t| := fun s t => clamp_lip δ s t
  have h0 : c 0 = 0 := by simp [hc, hδpos.le]
  obtain ⟨hdiff, hconv, hlip, hmin⟩ := build_props d φ c hd hm hl h0
  have hφ0 : φ 0 = 0 := by simp [hφ]
  -- value of φ above δ
  have hcδ : ∀ t, δ ≤ t → c t = δ := by
    intro t ht; simp [hc, min_eq_right ht, hδpos.le]
  have hφval : ∀ t, δ ≤ t → φ t = δ * t - δ ^ 2 / 2 := by
    intro t ht
    have e1 : ∫ s in (0:ℝ)..δ, c s = δ ^ 2 / 2 := by
      have : ∫ s in (0:ℝ)..δ, c s = ∫ s in (0:ℝ)..δ, s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hδpos.le] at hs
        simp only [hc]
        rw [min_eq_left hs.2, max_eq_right (by linarith [hs.1])]
      rw [this]; simp
    have e2 : ∫ s in δ..t, c s = (t - δ) * δ := by
      have : ∫ s in δ..t, c s = ∫ s in δ..t, δ := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact hcδ s hs.1
      rw [this]; simp
    show ∫ s in (0:ℝ)..t, c s = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), e1, e2]
    ring
  -- iterates
  have hiter : ∀ k : ℕ, k ≤ n → (fun a => a - h * c a)^[k] 1 = 1 - k * h * δ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hge : δ ≤ 1 - k * h * δ := by
        have hk' : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
        have : (k : ℝ) * h * δ ≤ n * h * δ := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hh.le) hδpos.le
        nlinarith
      simp only [hcδ _ hge]
      push_cast; ring
  refine ⟨fun w : Vec d => φ (w 0), EuclideanSpace.single 0 1, 0, hdiff, hconv, hlip, hmin, ?_, ?_⟩
  · simp
  · have hit := iter_coord d φ c hd h 1 n
    simp only [EuclideanSpace.single_apply, if_true] at hit
    show 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ φ ((iterate (fun w : Vec d => φ (w 0)) h (EuclideanSpace.single 0 1) n) 0) - φ ((0 : Vec d) 0)
    rw [hit, hiter n le_rfl]
    simp only [PiLp.zero_apply, hφ0]
    have hge : δ ≤ 1 - n * h * δ := by nlinarith
    rw [hφval _ hge]
    have : δ * (1 - n * h * δ) - δ ^ 2 / 2 - 0 = δ / 2 := by nlinarith
    rw [this, hδ]
    have : 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ 1 / (2 * (2 * (n : ℝ) * h + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ 1 / (2 * (2 * (n : ℝ) * h + 1)) := this
      _ = 1 / (2 * n * h + 1) / 2 := by field_simp

theorem quad_main (d n : ℕ) (h : ℝ) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      (1 - h) ^ (2 * n) / 2 ≤ f (iterate f h x n) - f minimizer := by
  set φ : ℝ → ℝ := fun t => t ^ 2 / 2 with hφ
  have hd : ∀ t, HasDerivAt φ t t := by
    intro t
    have := (hasDerivAt_pow 2 t).div_const 2
    exact this.congr_deriv (by simp)
  have hm : Monotone (fun t : ℝ => t) := fun a b hab => hab
  obtain ⟨hdiff, hconv, hlip, hmin⟩ := build_props d φ (fun t => t) hd hm (fun s t => le_rfl) rfl
  refine ⟨fun w : Vec d => φ (w 0), EuclideanSpace.single 0 1, 0, hdiff, hconv, hlip, hmin, ?_, ?_⟩
  · simp
  · have hit := iter_coord d φ (fun t => t) hd h 1 n
    have hpow : ∀ k : ℕ, (fun a : ℝ => a - h * a)^[k] 1 = (1 - h) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]; ring
    simp only [EuclideanSpace.single_apply, if_true] at hit
    show (1 - h) ^ (2 * n) / 2 ≤ φ ((iterate (fun w : Vec d => φ (w 0)) h (EuclideanSpace.single 0 1) n) 0) - φ ((0 : Vec d) 0)
    rw [hit, hpow n]
    simp only [hφ, PiLp.zero_apply]
    rw [pow_mul']
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα hrel
  have hr : 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ 1 / 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (1 : ℝ) ≤ 2 * n * α + 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  by_cases hmid : 0 < h ∧ h < α
  · exact huber_main d n α h hmid.1 hmid.2
  · obtain ⟨f, x, m, h1, h2, h3, h4, h5, h6⟩ := quad_main d n h
    refine ⟨f, x, m, h1, h2, h3, h4, h5, ?_⟩
    refine le_trans ?_ h6
    rw [not_and_or] at hmid
    simp only [not_lt] at hmid
    rcases hmid with hmid | hmid
    · refine hr.trans ?_
      have : (1 : ℝ) ≤ (1 - h) ^ (2 * n) := by
        apply one_le_pow₀
        nlinarith
      linarith
    · rw [← hrel, pow_mul, pow_mul]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
