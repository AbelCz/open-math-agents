import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hL y₀ yt hy₀ hyt a a' ha ha'
  intro htf
  have key : ∀ u v : Y, ‖u - v‖ ≤ ‖gy u - gy v‖ / μ := by
    intro u v
    rw [le_div_iff₀ hμ]
    by_cases h : ‖u - v‖ = 0
    · rw [h, zero_mul]; exact norm_nonneg _
    · have hpos : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      have h1 : μ * ‖u - v‖ ^ 2 ≤ ‖gy u - gy v‖ * ‖u - v‖ :=
        (hmono u v).trans (real_inner_le_norm _ _)
      have h2 : (‖u - v‖ * μ) * ‖u - v‖ ≤ ‖gy u - gy v‖ * ‖u - v‖ := by
        have : (‖u - v‖ * μ) * ‖u - v‖ = μ * ‖u - v‖ ^ 2 := by ring
        rw [this]; exact h1
      exact le_of_mul_le_mul_right h2 hpos
  have hgy : ∀ b, gy (yt b) = -(t • b) := fun b => eq_neg_of_add_eq_zero_left (hyt b)
  have h2 : ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ := by
    have := key (yt a) (yt a')
    have e : gy (yt a) - gy (yt a') = -(t • (a - a')) := by
      rw [hgy, hgy, smul_sub]; abel
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at this
    calc ‖yt a - yt a'‖ ≤ t * ‖a - a'‖ / μ := this
      _ = (t / μ) * ‖a - a'‖ := by ring
  refine ⟨?_, h2, ?_⟩
  · have := key (yt a) y₀
    rw [hgy, hy₀, sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at this
    refine this.trans ?_
    gcongr
  · show ‖(fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))‖ ≤ _
    have e : (fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) =
        t⁻¹ • (gx (yt a) - gx (yt a')) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      congr 1
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have h3 : ‖gx (yt a) - gx (yt a')‖ ≤ L * ‖yt a - yt a'‖ := by
      have := hL.dist_le_mul (yt a) (yt a')
      rwa [dist_eq_norm, dist_eq_norm] at this
    have h4 : ‖gx (yt a) - gx (yt a')‖ ≤ L * ((t / μ) * ‖a - a'‖) :=
      h3.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖ ≤ t⁻¹ * (L * ((t / μ) * ‖a - a'‖)) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 ht.le)
      _ = ((L : ℝ) / μ) * ‖a - a'‖ := by field_simp
