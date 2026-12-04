import OMAStatements.S_mo_265241
import Mathlib

open Set Metric Topology

namespace Fab3
open OMA.S_mo_265241

theorem rot_biholo {n : ℕ} (G : Set (Space n)) (z : Space n)
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → MapsTo (OMA.S_mo_265241.rotation z a) G G) (a : ℂ) (ha : ‖a‖ = 1) :
    IsBiholomorphism G (OMA.S_mo_265241.rotation z a) := by
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; exact zero_ne_one ha
  have hai : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  have hd : ∀ b : ℂ, DifferentiableOn ℂ (OMA.S_mo_265241.rotation z b) G := by
    intro b
    unfold OMA.S_mo_265241.rotation
    fun_prop
  refine ⟨hrot a ha, hd a, OMA.S_mo_265241.rotation z a⁻¹, hrot _ hai, hd _, fun x _ => ?_, fun x _ => ?_⟩
  · simp [OMA.S_mo_265241.rotation, smul_smul, inv_mul_cancel₀ ha0]
  · simp [OMA.S_mo_265241.rotation, smul_smul, mul_inv_cancel₀ ha0]

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hGo hGc _ hz _ hrot f hf hinv x hx
  have hrotinv : ∀ a : ℂ, ‖a‖ = 1 → ∀ y ∈ G, f (OMA.S_mo_265241.rotation z a y) = f y :=
    fun a ha y hy => hinv _ (Fab3.rot_biholo G z hrot a ha)
      (by simp [OMA.S_mo_265241.rotation]) y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hGo z hz
  have key : ∀ w : OMA.S_mo_265241.Space n, ‖w‖ < r / 2 → f (z + w) = f z := by
    intro w hw
    have hmem : ∀ a : ℂ, ‖a‖ < 2 → z + a • w ∈ G := by
      intro a ha
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have h0 := norm_nonneg a
      have h1 := norm_nonneg w
      nlinarith
    have hzw : z + w ∈ G := by
      have := hmem 1 (by simp)
      simpa using this
    have hdiff : DifferentiableOn ℂ (fun a : ℂ => f (z + a • w)) (ball (0 : ℂ) 2) := by
      intro a ha
      have ha' : ‖a‖ < 2 := by simpa using ha
      have h1 : DifferentiableAt ℂ f (z + a • w) := (hf _ (hmem a ha')).differentiableAt
      have h2 : DifferentiableAt ℂ (fun a : ℂ => z + a • w) a := by fun_prop
      exact (h1.comp a h2).differentiableWithinAt
    have hcl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 2 :=
      closedBall_subset_ball (by norm_num)
    have h1 := hdiff.diffContOnCl_ball hcl
    have h2 : DiffContOnCl ℂ (fun _ : ℂ => f (z + w)) (ball (0 : ℂ) 1) := diffContOnCl_const
    have hfr : EqOn (fun a : ℂ => f (z + a • w)) (fun _ : ℂ => f (z + w))
        (frontier (ball (0 : ℂ) 1)) := by
      intro a ha
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at ha
      have := hrotinv a ha (z + w) hzw
      simpa [OMA.S_mo_265241.rotation] using this
    have h3 := Complex.eqOn_closure_of_eqOn_frontier Metric.isBounded_ball h1 h2 hfr
    have h4 := h3 (subset_closure (mem_ball_self one_pos))
    simpa using h4.symm
  have hev : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hr)] with y hy
    have := key (y - z) (by rwa [mem_ball, dist_eq_norm] at hy)
    simpa using this
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hGc hz hev hx
