import OMAStatements.S_mo_206864

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206864.main := by
  intro N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < N := by omega
  set p : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2) with hpdef
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hp0 : 0 ≤ p := hp.le
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := bump
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := bump.contDiff
  have hφc : HasCompactSupport φ := bump.hasCompactSupport
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => bump.le_one
  have hφin : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, φ x = 1 :=
    fun x hx => bump.one_of_mem_closedBall (by simpa using hx)
  let w : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (⟨0, hN0⟩ : Fin N) (1 : ℝ)
  have hw : ‖w‖ = 1 := by simp [w]
  let c : ℕ → EuclideanSpace ℝ (Fin N) := fun k => ((k : ℝ) + 1) • w
  have hc : ∀ k, ‖c k‖ = (k : ℝ) + 1 := by
    intro k
    simp only [c, norm_smul, hw, Real.norm_eq_abs, mul_one]
    exact abs_of_pos (by positivity)
  let a : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have ha1 : ∀ k, 1 < a k := fun k => by
    simp only [a]
    have : (0:ℝ) < 1 / ((k:ℝ)+1) := by positivity
    linarith
  have ha2 : ∀ k, a k ≤ 2 := fun k => by
    simp only [a]
    have : 1 / ((k:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    linarith
  have hφd : Continuous (fun x => ‖fderiv ℝ φ x‖ ^ 2) := by
    have : Continuous (fderiv ℝ φ) := hφs.continuous_fderiv (by simp)
    fun_prop
  have hφdc : HasCompactSupport (fun x => ‖fderiv ℝ φ x‖ ^ 2) := by
    have := (hφc.fderiv ℝ).comp_left (g := fun v : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ => ‖v‖ ^ 2) (by simp)
    exact this
  have hint : MeasureTheory.Integrable (fun x => ‖fderiv ℝ φ x‖ ^ 2) MeasureTheory.volume := hφd.integrable_of_hasCompactSupport hφdc
  set I : ℝ := ∫ x, ‖fderiv ℝ φ x‖ ^ 2 with hI
  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg fun x => by positivity
  have hdiffφ : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hu : ∀ k, ∫ x, ‖fderiv ℝ (fun y => φ (y - c k)) x‖ ^ 2 = I := by
    intro k
    simp only [fderiv_comp_sub]
    exact MeasureTheory.integral_sub_right_eq_self (fun x => ‖fderiv ℝ φ x‖ ^ 2) (c k)
  have hv : ∀ k, ∫ x, ‖fderiv ℝ (fun y => a k * φ (y - c k)) x‖ ^ 2 = (a k) ^ 2 * I := by
    intro k
    have : ∀ x, fderiv ℝ (fun y => a k * φ (y - c k)) x = a k • fderiv ℝ φ (x - c k) := by
      intro x
      rw [fderiv_const_mul (by exact (hdiffφ.comp (differentiable_id.sub_const (c k))) x), fderiv_comp_sub]
    simp only [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_sub_right_eq_self (fun x => ‖fderiv ℝ φ x‖ ^ 2) (c k)
  have hdiff : ∀ k, ∫ x, ‖fderiv ℝ (fun y => φ (y - c k) - a k * φ (y - c k)) x‖ ^ 2
      = (1 / ((k:ℝ) + 1)) ^ 2 * I := by
    intro k
    have e : (fun y => φ (y - c k) - a k * φ (y - c k)) = fun y => (-(1 / ((k:ℝ)+1))) * φ (y - c k) := by
      funext y; simp only [a]; ring
    rw [e]
    have : ∀ x, fderiv ℝ (fun y => (-(1 / ((k:ℝ)+1))) * φ (y - c k)) x
        = (-(1 / ((k:ℝ)+1))) • fderiv ℝ φ (x - c k) := by
      intro x
      rw [fderiv_const_mul (by exact (hdiffφ.comp (differentiable_id.sub_const (c k))) x), fderiv_comp_sub]
    simp only [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_neg]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    exact MeasureTheory.integral_sub_right_eq_self (fun x => ‖fderiv ℝ φ x‖ ^ 2) (c k)
  have hGint : ∀ k, MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin N) =>
      |a k * φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1)))) := by
    intro k
    have hcu : HasCompactSupport (fun y => φ (y - c k)) :=
      hφc.comp_homeomorph (Homeomorph.subRight (c k))
    have hφcont : Continuous φ := hφs.continuous
    have hrp : Continuous fun t : ℝ => |t| ^ p := (Real.continuous_rpow_const hp.le).comp continuous_abs
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin N) =>
        |a k * φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1))) := by
      have : Continuous fun x : EuclideanSpace ℝ (Fin N) => φ (x - c k) :=
        hφcont.comp (continuous_id.sub continuous_const)
      fun_prop
    have hcs : HasCompactSupport fun x : EuclideanSpace ℝ (Fin N) =>
        |a k * φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1))) := by
      have hv : HasCompactSupport fun y : EuclideanSpace ℝ (Fin N) => a k * φ (y - c k) :=
        hcu.comp_left (g := fun t => a k * t) (by simp)
      refine hv.mono ?_
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro h0
      apply hx
      rw [h0]; simp [Real.zero_rpow hp.ne']
    exact hcont.integrable_of_hasCompactSupport hcs
  -- the nonlinearity
  refine ⟨fun x t => |t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1))), ?_, ?_, ?_,
    fun k y => φ (y - c k), fun k y => a k * φ (y - c k), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have : Continuous fun t : ℝ => |t| ^ p := (Real.continuous_rpow_const hp.le).comp continuous_abs
    fun_prop
  · intro t
    have : Continuous fun x : EuclideanSpace ℝ (Fin N) =>
        |t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1))) := by fun_prop
    exact this.measurable
  · intro x t
    have h0 : 0 ≤ min 1 (max 0 ((‖x‖ + 1) * (t - 1))) := le_min zero_le_one (le_max_left _ _)
    have h1 : min 1 (max 0 ((‖x‖ + 1) * (t - 1))) ≤ 1 := min_le_left _ _
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity : (0:ℝ) ≤ |t| ^ p)]
    exact mul_le_of_le_one_right (by positivity) h1
  · intro k
    have hcu : HasCompactSupport (fun y => φ (y - c k)) :=
      hφc.comp_homeomorph (Homeomorph.subRight (c k))
    have hsu : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ (y - c k)) :=
      hφs.comp (contDiff_id.sub contDiff_const)
    refine ⟨hsu, hcu, contDiff_const.mul hsu, ?_⟩
    exact hcu.comp_left (g := fun t => a k * t) (by simp)
  · intro k
    have hcu : HasCompactSupport (fun y => φ (y - c k)) :=
      hφc.comp_homeomorph (Homeomorph.subRight (c k))
    have hφcont : Continuous φ := hφs.continuous
    have hrp : Continuous fun t : ℝ => |t| ^ p := (Real.continuous_rpow_const hp.le).comp continuous_abs
    refine ⟨?_, ?_⟩
    · have : (fun x : EuclideanSpace ℝ (Fin N) =>
          |φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (φ (x - c k) - 1)))) = fun _ => 0 := by
        funext x
        have h1 : (‖x‖ + 1) * (φ (x - c k) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hφ1 (x - c k)])
        rw [max_eq_left h1]; simp
      simp only [this]
      exact MeasureTheory.integrable_zero _ _ _
    · exact hGint k
  · refine ⟨4 * I, fun k => ⟨?_, ?_⟩⟩
    · rw [hu k]; nlinarith
    · rw [hv k]
      have h1 := ha1 k
      have h2 := ha2 k
      have h3 : a k ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 hI0
  · simp only [hdiff]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.mul_const I
    simpa using h
  · refine ⟨(MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal, ?_, ?_⟩
    · exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    · intro k
      have hzero : (∫ x : EuclideanSpace ℝ (Fin N),
          |φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (φ (x - c k) - 1)))) = 0 := by
        have : (fun x : EuclideanSpace ℝ (Fin N) =>
            |φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (φ (x - c k) - 1)))) = fun _ => 0 := by
          funext x
          have h1 : (‖x‖ + 1) * (φ (x - c k) - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hφ1 (x - c k)])
          rw [max_eq_left h1]; simp
        rw [this]; simp
      rw [hzero, zero_sub, abs_neg]
      have hnn : ∀ x : EuclideanSpace ℝ (Fin N),
          0 ≤ |a k * φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1))) :=
        fun x => mul_nonneg (by positivity) (le_min zero_le_one (le_max_left _ _))
      rw [abs_of_nonneg (MeasureTheory.integral_nonneg hnn)]
      calc (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
          = (MeasureTheory.volume (Metric.ball (c k) 1)).toReal := by
            rw [MeasureTheory.Measure.addHaar_ball_center MeasureTheory.volume (c k) 1]
        _ = ∫ x in Metric.ball (c k) 1, (1 : ℝ) := by
            simp [MeasureTheory.Measure.real]
        _ ≤ ∫ x in Metric.ball (c k) 1,
              |a k * φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1))) := by
            refine MeasureTheory.setIntegral_mono_on ?_ (hGint k).integrableOn
              Metric.isOpen_ball.measurableSet ?_
            · exact MeasureTheory.integrableOn_const (by simp [measure_ball_lt_top.ne]) |>.mono_set (subset_refl _) |> fun h => h
            · intro x hx
              have hxc : ‖x - c k‖ < 1 := by simpa [dist_eq_norm] using hx
              have hφx : φ (x - c k) = 1 := hφin _ (by simpa using hxc.le)
              have hnorm : (k : ℝ) < ‖x‖ := by
                have := norm_sub_norm_le (c k) x
                rw [norm_sub_rev] at this
                have h2 := hc k
                linarith [norm_sub_rev x (c k), hxc, norm_sub_norm_le (c k) x]
              have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              have hge : 1 ≤ (‖x‖ + 1) * (a k * φ (x - c k) - 1) := by
                rw [hφx]
                simp only [a]
                have : (1 + 1 / ((k : ℝ) + 1)) * 1 - 1 = 1 / ((k : ℝ) + 1) := by ring
                rw [this]
                rw [mul_one_div, le_div_iff₀ hk1]
                linarith
              have hmin : min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1))) = 1 := by
                rw [max_eq_right (by linarith), min_eq_left hge]
              rw [hmin, mul_one]
              have : 1 ≤ |a k * φ (x - c k)| := by
                rw [hφx, mul_one, abs_of_pos (by linarith [ha1 k])]
                exact (ha1 k).le
              exact Real.one_le_rpow this hp.le
        _ ≤ ∫ x, |a k * φ (x - c k)| ^ p * min 1 (max 0 ((‖x‖ + 1) * (a k * φ (x - c k) - 1))) :=
            MeasureTheory.setIntegral_le_integral (hGint k) (Filter.Eventually.of_forall hnn)
