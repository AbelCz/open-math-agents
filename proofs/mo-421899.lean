import OMAStatements.S_mo_421899

-- Problem: Hölder continuity of Radon transform of smooth function
-- Upstream: formal-conjectures statements/mo-421899.lean:0 (declaration OMA.S_mo_421899.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open MeasureTheory
open OMA.S_mo_421899

lemma geom_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ‖w‖ = 1)
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖b • w + ι y‖ := by
  have h0 : inner ℝ (b • w) (ι y) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hι y, mul_zero]
  have h1 : ‖b • w + ι y‖ ^ 2 = b ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, h0, norm_smul, hw, LinearIsometry.norm_map]
    simp [Real.norm_eq_abs, sq_abs]
  have h2 : ‖y‖ ^ 2 ≤ ‖b • w + ι y‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg b]
  exact le_of_sq_le_sq h2 (norm_nonneg _)

lemma schwartz_bounds {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ (∀ x, (1 + ‖x‖) ^ (n + 1) * ‖f x‖ ≤ C0) ∧
      (∀ x, (1 + ‖x‖) ^ (n + 1) * ‖fderiv ℝ f x‖ ≤ C1) := by
  refine ⟨2 ^ (n + 1) * (Finset.Iic (n + 1, 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    2 ^ (n + 1) * (Finset.Iic (n + 1, 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
    ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · intro x
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1)
      (n := 0) le_rfl (by norm_num) f x
    simpa using this
  · intro x
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1)
      (n := 1) le_rfl le_rfl f x
    simpa using this

lemma mainpf (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
      (∃ M : ℝ,
        ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
          ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (∀ y, inner ℝ (ι y) w = 0) →
            ∀ b : ℝ, |radonTransform f w ι b| ≤ M) ∧
      (∃ α C : ℝ, 0 < α ∧ 0 < C ∧
        ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
          ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (∀ y, inner ℝ (ι y) w = 0) →
            ∀ b b' : ℝ,
              |radonTransform f w ι b' - radonTransform f w ι b| ≤ C * |b' - b| ^ α) := by
  obtain ⟨C0, C1, hC0, hC1, h0, h1⟩ := schwartz_bounds f
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (1 + ‖y‖) ^ (-((n + 1 : ℕ) : ℝ)) with hG
  have hGi : Integrable G volume := by
    apply integrable_one_add_norm
    simp
  have hGpos : ∀ y, 0 < G y := fun y => Real.rpow_pos_of_pos (by positivity) _
  have hGnat : ∀ y, G y = ((1 + ‖y‖) ^ (n + 1))⁻¹ := fun y => by
    simp only [hG]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  -- pointwise bounds
  have bf : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
      ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ) (y : EuclideanSpace ℝ (Fin n)), |f (b • w + ι y)| ≤ C0 * G y := by
    intro w hw ι hι b y
    have hy := geom_norm w hw ι hι b y
    have h := h0 (b • w + ι y)
    rw [Real.norm_eq_abs] at h
    have hpos : 0 < (1 + ‖y‖) ^ (n + 1) := by positivity
    have hle : (1 + ‖y‖) ^ (n + 1) ≤ (1 + ‖b • w + ι y‖) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [hGnat y]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc |f (b • w + ι y)| * (1 + ‖y‖) ^ (n + 1)
        ≤ |f (b • w + ι y)| * (1 + ‖b • w + ι y‖) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ C0 := by linarith [h]
  have bd : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))), ‖w‖ = 1 →
      ∀ (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ (b : ℝ) (y : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ f (b • w + ι y)‖ ≤ C1 * G y := by
    intro w hw ι hι b y
    have hy := geom_norm w hw ι hι b y
    have h := h1 (b • w + ι y)
    have hpos : 0 < (1 + ‖y‖) ^ (n + 1) := by positivity
    have hle : (1 + ‖y‖) ^ (n + 1) ≤ (1 + ‖b • w + ι y‖) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [hGnat y]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖fderiv ℝ f (b • w + ι y)‖ * (1 + ‖y‖) ^ (n + 1)
        ≤ ‖fderiv ℝ f (b • w + ι y)‖ * (1 + ‖b • w + ι y‖) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ C1 := by linarith [h]
  have hI0 : 0 ≤ ∫ y, G y := integral_nonneg (fun y => (hGpos y).le)
  refine ⟨⟨C0 * ∫ y, G y, ?_⟩, ⟨1, C1 * (∫ y, G y) + 1, one_pos, by positivity, ?_⟩⟩
  · intro w hw ι hι b
    unfold radonTransform
    have := norm_integral_le_of_norm_le (f := fun y : EuclideanSpace ℝ (Fin n) => f (b • w + ι y))
      (hGi.const_mul C0)
      (ae_of_all _ (fun y => by simpa [Real.norm_eq_abs] using bf w hw ι hι b y))
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  · intro w hw ι hι b b'
    have hFi : ∀ t : ℝ, Integrable (fun y : EuclideanSpace ℝ (Fin n) => f (t • w + ι y)) volume :=
      fun t => Integrable.mono' (hGi.const_mul C0)
        ((f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable)
        (ae_of_all _ (fun y => by simpa [Real.norm_eq_abs] using bf w hw ι hι t y))
    unfold radonTransform
    rw [← integral_sub (hFi b') (hFi b)]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ (C1 * |b' - b|) * G y := by
      intro y
      let φ : ℝ → ℝ := fun t => f (t • w + ι y)
      have hφ : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ f (t • w + ι y) w) t := by
        intro t
        have h1 : HasDerivAt (fun t : ℝ => t • w + ι y) w t := by
          simpa using ((hasDerivAt_id t).smul_const w).add_const (ι y)
        exact (f.differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
      have hb : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv φ t‖ ≤ C1 * G y := by
        intro t _
        rw [(hφ t).deriv]
        calc ‖fderiv ℝ f (t • w + ι y) w‖ ≤ ‖fderiv ℝ f (t • w + ι y)‖ * ‖w‖ :=
              (fderiv ℝ f (t • w + ι y)).le_opNorm w
          _ ≤ C1 * G y := by rw [hw, mul_one]; exact bd w hw ι hι t y
      have := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hφ t).differentiableAt) hb (Set.mem_univ b) (Set.mem_univ b')
      calc ‖f (b' • w + ι y) - f (b • w + ι y)‖ = ‖φ b' - φ b‖ := rfl
        _ ≤ C1 * G y * ‖b' - b‖ := this
        _ = (C1 * |b' - b|) * G y := by rw [Real.norm_eq_abs]; ring
    have := norm_integral_le_of_norm_le
      (f := fun y : EuclideanSpace ℝ (Fin n) => f (b' • w + ι y) - f (b • w + ι y))
      (hGi.const_mul (C1 * |b' - b|)) (ae_of_all _ hpt)
    rw [integral_const_mul, Real.norm_eq_abs] at this
    rw [Real.rpow_one]
    calc _ ≤ (C1 * |b' - b|) * ∫ y, G y := this
      _ ≤ (C1 * (∫ y, G y) + 1) * |b' - b| := by
        nlinarith [abs_nonneg (b' - b), mul_nonneg hC1 (abs_nonneg (b' - b))]

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  exact mainpf n f
