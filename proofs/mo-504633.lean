import OMAStatements.S_mo_504633
import Mathlib

namespace Fab3

open MeasureTheory Metric Module Pointwise

theorem fatten (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (c d : EuclideanSpace ℝ (Fin n)) (r ρ R : ℝ)
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hR : 0 < R) (hin : closedBall c ρ ⊆ K) (hout : K ⊆ closedBall d R) :
    ((1 + r / R)^n - 1) * (volume K).toReal ≤
        (volume (K + closedBall 0 r)).toReal - (volume K).toReal ∧
      (volume (K + closedBall 0 r)).toReal - (volume K).toReal ≤
        ((1 + r / ρ)^n - 1) * (volume K).toReal := by
  have hVfin : volume K < ⊤ := hK.measure_lt_top
  have hWfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) < ⊤ :=
    (hK.add (isCompact_closedBall 0 r)).measure_lt_top
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hvol : ∀ (x : EuclideanSpace ℝ (Fin n)) (a : ℝ), 0 ≤ a →
      (volume (AffineMap.homothety x (1 + a) '' K)).toReal = (1 + a)^n * (volume K).toReal := by
    intro x a ha
    rw [Measure.addHaar_image_homothety, hfr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity)]
  have hvolfin : ∀ (x : EuclideanSpace ℝ (Fin n)) (a : ℝ),
      volume (AffineMap.homothety x (1 + a) '' K) < ⊤ := by
    intro x a
    rw [Measure.addHaar_image_homothety]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVfin
  -- lower inclusion
  have hlow : AffineMap.homothety d (1 + r / R) '' K ⊆ K + closedBall 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_add.mpr ⟨x, hx, (r / R) • (x - d), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have h1 : ‖x - d‖ ≤ R := by
        have := hout hx
        rwa [mem_closedBall, dist_eq_norm] at this
      calc r / R * ‖x - d‖ ≤ r / R * R := by gcongr
        _ = r := by field_simp
    · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
  -- upper inclusion
  have hup : K + closedBall 0 r ⊆ AffineMap.homothety c (1 + r / ρ) '' K := by
    rintro _ ⟨k, hk, b, hb, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hb
    rcases hr.eq_or_lt with h0 | hrpos
    · have hb0 : b = 0 := by
        rw [← h0] at hb
        exact norm_le_zero_iff.mp hb
      refine ⟨k, hk, ?_⟩
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, hb0, ← h0]
      simp
    · have ht : 0 < r / ρ := by positivity
      have hu : c + (ρ / r) • b ∈ K := by
        apply hin
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        calc ρ / r * ‖b‖ ≤ ρ / r * r := by gcongr
          _ = ρ := by field_simp
      have hy : (1 / (1 + r / ρ)) • k + ((r / ρ) / (1 + r / ρ)) • (c + (ρ / r) • b) ∈ K := by
        apply hconv hk hu (by positivity) (by positivity)
        field_simp
      refine ⟨_, hy, ?_⟩
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      match_scalars <;> field_simp <;> ring
  have h1 := ENNReal.toReal_mono hWfin.ne (measure_mono hlow)
  have h2 := ENNReal.toReal_mono (hvolfin c (r / ρ)).ne (measure_mono hup)
  rw [hvol d (r / R) (by positivity)] at h1
  rw [hvol c (r / ρ) (by positivity)] at h2
  constructor <;> linarith

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hconv c d r ρ R hr hρ hR hin hout
  exact Fab3.fatten n K hK hconv c d r ρ R hr hρ hR hin hout
