import OMAStatements.S_mo_24049
import Mathlib

open MeasureTheory

lemma u_sum (β z : ℝ) :
    (if 0 < z then z ^ 2 else -β * z ^ 2) + (if 0 < -z then (-z) ^ 2 else -β * (-z) ^ 2)
      = (1 - β) * z ^ 2 := by
  rcases lt_trichotomy z 0 with h | h | h
  · have : ¬ 0 < z := by linarith
    have h2 : 0 < -z := by linarith
    simp only [this, h2, if_false, if_true]; ring
  · subst h; simp
  · have h2 : ¬ 0 < -z := by linarith
    simp only [h, h2, if_false, if_true]; ring

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hsw hng hswap hneg hβ u hint a
  set g : ℝ → Ω → ℝ := fun a w => a * X w + (1 - a) * Y w with hg
  have hgneg : ∀ a w, g a (neg w) = -(g a w) := by
    intro a w; simp only [hg, (hneg w).1, (hneg w).2]; ring
  have hgsw : ∀ a w, g a (swap w) = g (1 - a) w := by
    intro a w; simp only [hg, (hswap w).1, (hswap w).2]; ring
  have hI2 : ∀ a, Integrable (fun w => u (-(g a w))) μ := by
    intro a
    have := (hng.integrable_comp_emb neg.measurableEmbedding).2 (hint a)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    show u (g a (neg w)) = u (-(g a w))
    rw [hgneg]
  have hE : ∀ a, ∫ w, u (g a w) ∂μ = (1 - β) / 2 * ∫ w, (g a w) ^ 2 ∂μ := by
    intro a
    have h1 : ∫ w, u (g a w) ∂μ = ∫ w, u (-(g a w)) ∂μ := by
      rw [← hng.integral_comp neg.measurableEmbedding]
      simp only [hgneg]
    have h2 : ∫ w, u (g a w) ∂μ + ∫ w, u (-(g a w)) ∂μ = (1 - β) * ∫ w, (g a w) ^ 2 ∂μ := by
      rw [← integral_add (hint a) (hI2 a), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      exact u_sum β (g a w)
    linarith
  have hsq : ∀ a, 1 < β → Integrable (fun w => (g a w) ^ 2) μ := by
    intro a hb
    have := ((hint a).add (hI2 a)).const_mul (1 / (1 - β))
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    have h := u_sum β (g a w)
    simp only [Pi.add_apply]
    show 1 / (1 - β) * (u (g a w) + u (-(g a w))) = (g a w) ^ 2
    have h' : u (g a w) + u (-(g a w)) = (1 - β) * (g a w) ^ 2 := h
    rw [h']
    have : (1 - β) ≠ 0 := by linarith
    field_simp
  show ∫ w, u (g a w) ∂μ ≤ ∫ w, u (g (1/2) w) ∂μ
  rw [hE a, hE (1/2)]
  rcases hβ.eq_or_lt with h | h
  · subst h; simp
  · have hsw' : ∫ w, (g (1 - a) w) ^ 2 ∂μ = ∫ w, (g a w) ^ 2 ∂μ := by
      rw [← hsw.integral_comp swap.measurableEmbedding]
      simp only [hgsw, sub_sub_cancel]
    have hle : ∫ w, (g (1/2) w) ^ 2 ∂μ ≤ ∫ w, (g a w) ^ 2 ∂μ := by
      have hI : Integrable (fun w => (1/2 : ℝ) * ((g a w) ^ 2 + (g (1 - a) w) ^ 2)) μ :=
        ((hsq a h).add (hsq (1 - a) h)).const_mul _
      have := integral_mono (hsq (1/2) h) hI (fun w => by
        simp only [hg]
        nlinarith [sq_nonneg ((a * X w + (1 - a) * Y w) - ((1 - a) * X w + (1 - (1 - a)) * Y w))])
      rw [integral_const_mul, integral_add (hsq a h) (hsq (1 - a) h), hsw'] at this
      linarith
    have : (1 - β) / 2 ≤ 0 := by linarith
    nlinarith
