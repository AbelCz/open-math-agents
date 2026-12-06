import OMAStatements.S_mo_302846
open OMA.S_mo_302846 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    unfold functional
    have : (fun x => |u x|) =ᵐ[volume] fun x => |v x| := h.mono fun x hx => by simp [hx]
    rw [integral_congr_ae this]
  · intro u z
    unfold functional
    rw [integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨f, hfm, hf⟩
    have hf0 : f (0, 0) = 0 := by
      have := hf (fun _ => 0) contDiff_const HasCompactSupport.zero
      simp [functional] at this
      simpa using this
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    let u0 : ℝ → ℝ := fun x => b x
    let v : ℝ → ℝ := fun x => b (x - 10)
    have hu0 : ContDiff ℝ (↑(⊤ : ℕ∞)) u0 := b.contDiff
    have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v := b.contDiff.comp (contDiff_id.sub contDiff_const)
    have hu0c : HasCompactSupport u0 := b.hasCompactSupport
    have hvc : HasCompactSupport v := hu0c.comp_homeomorph (Homeomorph.subRight (10 : ℝ))
    have hu0z : ∀ x, 2 ≤ |x| → u0 x = 0 := fun x hx => b.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
    have hu0z' : ∀ x, 2 < |x| → deriv u0 x = 0 := by
      intro x hx
      have : u0 =ᶠ[nhds x] fun _ => (0:ℝ) := by
        have hopen : IsOpen {y : ℝ | 2 < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hx] with y hy using hu0z y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    have hvz : ∀ x, 2 ≤ |x - 10| → v x = 0 := fun x hx => hu0z _ hx
    have hvz' : ∀ x, 2 < |x - 10| → deriv v x = 0 := by
      intro x hx
      have : v =ᶠ[nhds x] fun _ => (0:ℝ) := by
        have hopen : IsOpen {y : ℝ | 2 < |y - 10|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
        filter_upwards [hopen.mem_nhds hx] with y hy using hvz y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    have hdiff_u : Differentiable ℝ u0 := hu0.differentiable (by simp)
    have hdiff_v : Differentiable ℝ v := hv.differentiable (by simp)
    set w : ℝ → ℝ := fun x => u0 x + v x with hw
    have hwc : ContDiff ℝ (↑(⊤ : ℕ∞)) w := hu0.add hv
    have hwcs : HasCompactSupport w := hu0c.add hvc
    have hderiv : ∀ x, deriv w x = deriv u0 x + deriv v x := fun x => deriv_add (hdiff_u x) (hdiff_v x)
    -- additivity
    have hpt : ∀ x, f (w x, deriv w x) = f (u0 x, deriv u0 x) + f (v x, deriv v x) := by
      intro x
      have hwx : w x = u0 x + v x := rfl
      rw [hwx, hderiv]
      by_cases hx : |x| < 5
      · have h1 : 2 < |x - 10| := by
          have := abs_sub_abs_le_abs_sub (10 : ℝ) x
          rw [abs_sub_comm] at this
          have h10 : |(10:ℝ)| = 10 := by norm_num
          rw [h10] at this; linarith
        rw [hvz x h1.le, hvz' x h1]; simp [hf0]
      · push Not at hx
        have h1 : 2 < |x| := by linarith
        rw [hu0z x h1.le, hu0z' x h1]; simp [hf0]
    have hm1 : Measurable fun x => f (u0 x, deriv u0 x) :=
      hfm.comp (hdiff_u.continuous.measurable.prodMk (measurable_deriv u0))
    have hlint : ∫⁻ x, f (w x, deriv w x) = (∫⁻ x, f (u0 x, deriv u0 x)) + ∫⁻ x, f (v x, deriv v x) := by
      simp_rw [hpt]
      exact lintegral_add_left hm1 _
    rw [← hf w hwc hwcs, ← hf u0 hu0 hu0c, ← hf v hv hvc] at hlint
    -- compute
    have hint_u : Integrable (fun x => |u0 x|) :=
      (hdiff_u.continuous.integrable_of_hasCompactSupport hu0c).abs
    have hint_v : Integrable (fun x => |v x|) :=
      (hdiff_v.continuous.integrable_of_hasCompactSupport hvc).abs
    have habs : ∀ x, |w x| = |u0 x| + |v x| := by
      intro x
      have hwx : w x = u0 x + v x := rfl
      rw [hwx]
      by_cases hx : |x| < 5
      · have h1 : 2 < |x - 10| := by
          have := abs_sub_abs_le_abs_sub (10 : ℝ) x
          rw [abs_sub_comm] at this
          have h10 : |(10:ℝ)| = 10 := by norm_num
          rw [h10] at this; linarith
        rw [hvz x h1.le]; simp
      · push Not at hx
        have h1 : 2 < |x| := by linarith
        rw [hu0z x h1.le]; simp
    have hA : 0 < ∫ x, |u0 x| := by
      have h := b.integral_pos (μ := volume)
      have : (fun x => |u0 x|) = fun x => b x := by
        funext x; exact abs_of_nonneg b.nonneg
      rw [this]; exact h
    have hAv : ∫ x, |v x| = ∫ x, |u0 x| := by
      exact integral_sub_right_eq_self (fun x => |u0 x|) 10
    have hAw : ∫ x, |w x| = (∫ x, |u0 x|) + ∫ x, |v x| := by
      simp_rw [habs]; exact integral_add hint_u hint_v
    set A := ∫ x, |u0 x| with hAdef
    unfold functional at hlint
    rw [hAw, hAv] at hlint
    have h2 : ENNReal.ofReal ((A + A) ^ 2) = ENNReal.ofReal (A ^ 2 + A ^ 2) := by
      rw [hlint, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)] at h2
    nlinarith
