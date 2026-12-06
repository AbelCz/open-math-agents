import OMAStatements.S_mo_235223
import Mathlib

-- Problem: probability an n-point set has diameter smaller than 1
-- Upstream: formal-conjectures statements/mo-235223.lean:0 (declaration OMA.S_mo_235223.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_235223 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  have hsub : (Set.univ.pi fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      config n d := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_ball, dist_zero_right] at hx
    refine ⟨fun i => by linarith [hx i], fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ < 1 := by linarith [hx i, hx j]
  have hvol : volume (Set.univ.pi fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
    rw [volume_pi_pi]; simp
  have h1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤ volume (config n d) := by
    rw [← hvol]; exact measure_mono hsub
  refine ⟨h1, ?_⟩
  have hb : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      (1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_ball_of_pos _ _ (by norm_num : (0:ℝ) < 1 / 2)]
    simp [finrank_euclideanSpace, ENNReal.ofReal_pow, ENNReal.inv_pow]
  calc (1 / 2 : ENNReal) ^ (n * d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ n
      = ((1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ n := by
        rw [mul_pow, ← pow_mul, mul_comm d n]
    _ = _ := by rw [← hb]
    _ ≤ _ := h1
