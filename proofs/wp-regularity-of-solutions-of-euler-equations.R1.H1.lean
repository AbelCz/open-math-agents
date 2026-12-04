import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1
import Mathlib

-- Step wp-regularity-of-solutions-of-euler-equations.R1.H1: hypothesis H1 of reduction wp-regularity-of-solutions-of-euler-equations.R1
-- Credit: @AbelCz
-- H1 := (∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →     (∀ x : Vec, ‖u₀ x‖ ≤ 1) → (∃ x : Vec, ‖u₀ x‖ = 1) →     ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p) →   (∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →     ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p)

namespace OMA.EulerScalingH1

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff

theorem div_smul (u : Vec → Vec) (c : ℝ) (x : Vec) (hu : DifferentiableAt ℝ u x) :
    divergence (fun y => c • u y) x = c * divergence u x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hd : DifferentiableAt ℝ (fun y => u y i) x := differentiableAt_euclidean.mp hu i
  have he : (fun y => (c • u y) i) = c • (fun y => u y i) := by
    funext y
    simp
  rw [he, fderiv_const_smul hd]
  simp

theorem decay_smul (u₀ : Vec → Vec) (c : ℝ) (h : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => c • u₀ x) := by
  refine ⟨fun x => ?_, h.smooth.const_smul c, fun m K => ?_⟩
  · rw [div_smul u₀ c x (h.smooth.differentiable (by simp) x), h.div_free x, mul_zero]
  · obtain ⟨C, hC⟩ := h.decay m K
    refine ⟨|c| * C, fun x => ?_⟩
    have hcd : ContDiffAt ℝ m u₀ x := h.smooth.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

theorem zero_sol (u₀ : Vec → Vec) (h0 : ∀ x, u₀ x = 0) :
    EulerGlobalSmoothSolution u₀ (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _
    simp [gradient]
  · intro x t _
    simp [divergence]
  · intro x
    simp [h0 x]
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro t _
    simp
  · exact ⟨1, fun t _ => by simp⟩

theorem scale_sol (w₀ : Vec → Vec) (w : Vec → ℝ → Vec) (q : Vec → ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : EulerGlobalSmoothSolution w₀ w q) :
    EulerGlobalSmoothSolution (fun x => c • w₀ x) (fun x t => c • w x (c * t))
      (fun x t => c ^ 2 * q x (c * t)) := by
  have hmaps : ∀ t : ℝ, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  have hwx : ∀ s : ℝ, 0 ≤ s → ContDiff ℝ ∞ (fun y : Vec => w y s) := by
    intro s hs
    have h1 : ContDiffOn ℝ ∞ (fun y : Vec => Function.uncurry w (y, s)) Set.univ :=
      h.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun y _ => ⟨Set.mem_univ _, hs⟩)
    exact contDiffOn_univ.mp h1
  have hqx : ∀ s : ℝ, 0 ≤ s → ContDiff ℝ ∞ (fun y : Vec => q y s) := by
    intro s hs
    have h1 : ContDiffOn ℝ ∞ (fun y : Vec => Function.uncurry q (y, s)) Set.univ :=
      h.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun y _ => ⟨Set.mem_univ _, hs⟩)
    exact contDiffOn_univ.mp h1
  have hwt : ∀ x : Vec, ContDiffOn ℝ ∞ (fun t : ℝ => w x t) (Set.Ici 0) := by
    intro x
    exact h.velocity_smooth.comp (f := fun t : ℝ => (x, t))
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht => ⟨Set.mem_univ _, ht⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    have hs := hmaps t ht
    have hE := h.euler x (c * t) hs
    -- time derivative
    have hd1 : HasDerivWithinAt (fun s : ℝ => w x s) (derivWithin (fun s : ℝ => w x s) (Set.Ici 0) (c * t))
        (Set.Ici 0) (c * t) :=
      ((hwt x).differentiableOn (by simp) (c * t) hs).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t : ℝ => c * t) c (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
    have hd3 := (hd1.scomp t hd2 (fun t ht => hmaps t ht)).const_smul c
    have hT : derivWithin (fun t : ℝ => c • w x (c * t)) (Set.Ici 0) t
        = c ^ 2 • derivWithin (fun s : ℝ => w x s) (Set.Ici 0) (c * t) := by
      rw [show (fun t : ℝ => c • w x (c * t)) = c • ((fun s : ℝ => w x s) ∘ (fun t : ℝ => c * t)) from rfl,
        hd3.derivWithin (uniqueDiffOn_Ici 0 t ht), smul_smul, sq]
    have hF : fderiv ℝ (fun y : Vec => c • w y (c * t)) x (c • w x (c * t))
        = c ^ 2 • fderiv ℝ (fun y : Vec => w y (c * t)) x (w x (c * t)) := by
      rw [show (fun y : Vec => c • w y (c * t)) = c • (fun y : Vec => w y (c * t)) from rfl,
        fderiv_const_smul ((hwx _ hs).differentiable (by simp) x)]
      simp [smul_smul, sq]
    have hG : gradient (fun y : Vec => c ^ 2 * q y (c * t)) x
        = c ^ 2 • gradient (fun y : Vec => q y (c * t)) x := by
      unfold gradient
      rw [show (fun y : Vec => c ^ 2 * q y (c * t)) = c ^ 2 • (fun y : Vec => q y (c * t)) from rfl,
        fderiv_const_smul ((hqx _ hs).differentiable (by simp) x)]
      simp
    show derivWithin (fun t : ℝ => c • w x (c * t)) (Set.Ici 0) t
      + fderiv ℝ (fun y : Vec => c • w y (c * t)) x (c • w x (c * t))
      = -gradient (fun y : Vec => c ^ 2 * q y (c * t)) x
    rw [hT, hF, hG, ← smul_add, ← smul_neg]
    exact congrArg _ hE
  · intro x t ht
    have hs := hmaps t ht
    show divergence (fun y : Vec => c • w y (c * t)) x = 0
    rw [div_smul _ c x ((hwx _ hs).differentiable (by simp) x)]
    have := h.div_free x (c * t) hs
    rw [show divergence (fun y : Vec => w y (c * t)) x = 0 from this, mul_zero]
  · intro x
    show c • w x (c * 0) = c • w₀ x
    rw [mul_zero, h.initial_condition x]
  · have hg : ContDiff ℝ ∞ (fun z : Vec × ℝ => (z.1, c * z.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    have h1 := (h.velocity_smooth.comp hg.contDiffOn
      (fun z (hz : z ∈ (Set.univ : Set Vec) ×ˢ Set.Ici (0 : ℝ)) => ⟨Set.mem_univ _, hmaps _ hz.2⟩)).const_smul c
    exact h1
  · have hg : ContDiff ℝ ∞ (fun z : Vec × ℝ => (z.1, c * z.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    have h1 := contDiffOn_const (c := c ^ 2) |>.mul (h.pressure_smooth.comp hg.contDiffOn
      (fun z (hz : z ∈ (Set.univ : Set Vec) ×ˢ Set.Ici (0 : ℝ)) => ⟨Set.mem_univ _, hmaps _ hz.2⟩))
    exact h1
  · intro t ht
    have h1 := (h.integrable (c * t) (hmaps t ht)).const_mul c
    have he : (fun x : Vec => ‖c • w x (c * t)‖) = fun x : Vec => c * ‖w x (c * t)‖ := by
      funext x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    show MemLp (fun x : Vec => ‖c • w x (c * t)‖) 2 volume
    rw [he]
    exact h1
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    have he : (fun x : Vec => ‖c • w x (c * t)‖ ^ 2) = fun x : Vec => c ^ 2 * ‖w x (c * t)‖ ^ 2 := by
      funext x
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    show (∫ x : Vec, ‖c • w x (c * t)‖ ^ 2) < c ^ 2 * E
    rw [he, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (c * t) (hmaps t ht)) (by positivity)

theorem exists_max (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) (x₀ : Vec)
    (hx₀ : u₀ x₀ ≠ 0) : ∃ xm : Vec, 0 < ‖u₀ xm‖ ∧ ∀ x, ‖u₀ x‖ ≤ ‖u₀ xm‖ := by
  obtain ⟨C, hC⟩ := h.decay 0 1
  have hC' : ∀ x, ‖u₀ x‖ ≤ C / (1 + ‖x‖) := by
    intro x
    have := hC x
    rwa [norm_iteratedFDeriv_zero, Real.rpow_one] at this
  have ha : 0 < ‖u₀ x₀‖ := norm_pos_iff.mpr hx₀
  have hcont : ContinuousOn (fun x => ‖u₀ x‖) (Metric.closedBall (0 : Vec) (C / ‖u₀ x₀‖ + ‖x₀‖)) :=
    h.smooth.continuous.norm.continuousOn
  have hCpos : 0 < C := by
    have h1 := hC' x₀
    have h2 : 0 < C / (1 + ‖x₀‖) := lt_of_lt_of_le ha h1
    have h3 : 0 < 1 + ‖x₀‖ := by positivity
    exact (div_pos_iff_of_pos_right h3).mp h2
  have hx₀mem : x₀ ∈ Metric.closedBall (0 : Vec) (C / ‖u₀ x₀‖ + ‖x₀‖) := by
    rw [mem_closedBall_zero_iff]
    have : 0 ≤ C / ‖u₀ x₀‖ := by positivity
    linarith
  obtain ⟨xm, _, hmax⟩ := (isCompact_closedBall (0 : Vec) (C / ‖u₀ x₀‖ + ‖x₀‖)).exists_isMaxOn
    ⟨x₀, hx₀mem⟩ hcont
  have hge : ‖u₀ x₀‖ ≤ ‖u₀ xm‖ := hmax hx₀mem
  refine ⟨xm, lt_of_lt_of_le ha hge, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Vec) (C / ‖u₀ x₀‖ + ‖x₀‖)
  · exact hmax hx
  · rw [mem_closedBall_zero_iff, not_le] at hx
    have h1 : C / ‖u₀ x₀‖ < 1 + ‖x‖ := by
      have := norm_nonneg x₀
      linarith
    have h2 : C < (1 + ‖x‖) * ‖u₀ x₀‖ := (div_lt_iff₀ ha).mp h1
    have h3 : C / (1 + ‖x‖) < ‖u₀ x₀‖ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith [hC' x]

end OMA.EulerScalingH1

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro hyp u₀ h
  by_cases h0 : ∀ x, u₀ x = 0
  · exact ⟨_, _, OMA.EulerScalingH1.zero_sol u₀ h0⟩
  · rw [not_forall] at h0
    obtain ⟨x₀, hx₀⟩ := h0
    obtain ⟨xm, hpos, hmax⟩ := OMA.EulerScalingH1.exists_max u₀ h x₀ hx₀
    have hw₀ := OMA.EulerScalingH1.decay_smul u₀ (‖u₀ xm‖)⁻¹ h
    have hle : ∀ x, ‖(‖u₀ xm‖)⁻¹ • u₀ x‖ ≤ 1 := by
      intro x
      rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax x
    have heq : ∃ x, ‖(‖u₀ xm‖)⁻¹ • u₀ x‖ = 1 := by
      refine ⟨xm, ?_⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne.symm]
    obtain ⟨w, q, hwq⟩ := hyp _ hw₀ hle heq
    have hs := OMA.EulerScalingH1.scale_sol _ w q ‖u₀ xm‖ hpos hwq
    have hfun : (fun x => ‖u₀ xm‖ • (‖u₀ xm‖)⁻¹ • u₀ x) = u₀ := by
      funext x
      rw [smul_smul, mul_inv_cancel₀ hpos.ne.symm, one_smul]
    rw [hfun] at hs
    exact ⟨_, _, hs⟩
