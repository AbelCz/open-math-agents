import OMAStatements.S_mo_274992

open OMA.S_mo_274992 Set MeasureTheory
open scoped ZeroAtInfty

lemma son52_bd (h : C₀(ℝ, ℝ)) (x : ℝ) : ‖h x‖ ≤ ‖h‖ :=
  BoundedContinuousFunction.norm_coe_le_norm h.toBCF x

lemma son52_int (u : ℝ → ℝ) (hu : IntegrableOn u (Ioi (0 : ℝ))) (h : C₀(ℝ, ℝ)) :
    IntegrableOn (fun p => u p * h p) (Ioi (0 : ℝ)) :=
  Integrable.mul_bdd hu h.continuous.aestronglyMeasurable (c := ‖h‖)
    (Filter.Eventually.of_forall (son52_bd h))

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK hKab f g hf hg hf0
  -- the functional
  have hint : ∀ (h : C₀(ℝ, ℝ)) (q : ℝ), IntegrableOn (fun p => K q p * h p) (Ioi (0 : ℝ)) :=
    fun h q => son52_int _ (hK q) h
  have hintb : ∀ (h : C₀(ℝ, ℝ)), IntegrableOn (fun p => b p * h p) (Ioi (0 : ℝ)) :=
    fun h => son52_int _ hb h
  -- key lemma
  have L : ∀ h : C₀(ℝ, ℝ), fixed K h → (∫ p in Ioi (0 : ℝ), b p * h p) = 0 → h = 0 := by
    intro h hfix hlam
    have hbound : ‖h‖ ≤ r * ‖h‖ := by
      have hC : (0 : ℝ) ≤ r * ‖h‖ := by positivity
      have := (BoundedContinuousFunction.norm_le (f := h.toBCF) hC).2 (fun q => by
        show ‖h q‖ ≤ r * ‖h‖
        rw [← hfix q]
        have e : (∫ p in Ioi (0 : ℝ), K q p * h p)
            = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p := by
          have h1 : (∫ p in Ioi (0 : ℝ), a q * b p * h p) = 0 := by
            have : (fun p => a q * b p * h p) = fun p => a q * (b p * h p) := by
              funext p; ring
            rw [this, integral_const_mul, hlam, mul_zero]
          have h2 : IntegrableOn (fun p => a q * b p * h p) (Ioi (0 : ℝ)) := by
            have : (fun p => a q * b p * h p) = fun p => a q * (b p * h p) := by
              funext p; ring
            rw [this]; exact (hintb h).const_mul _
          have : (fun p => (K q p - a q * b p) * h p)
              = fun p => K q p * h p - a q * b p * h p := by
            funext p; ring
          rw [this, integral_sub (hint h q) h2, h1, sub_zero]
        rw [e]
        have hDint : IntegrableOn (fun p => K q p - a q * b p) (Ioi (0 : ℝ)) :=
          (hK q).sub (hb.const_mul (a q))
        calc ‖∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p‖
            ≤ ∫ p in Ioi (0 : ℝ), ‖(K q p - a q * b p) * h p‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖h‖ := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall (fun p => norm_nonneg _)
              · exact (hDint.abs.mul_const _)
              · exact Filter.Eventually.of_forall (fun p => by
                  beta_reduce
                  rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left (son52_bd h p) (abs_nonneg _))
          _ = (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖h‖ := integral_mul_const _ _
          _ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right (hKab q) (norm_nonneg _))
      exact this
    have : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
    exact norm_eq_zero.1 this
  have hlf : (∫ p in Ioi (0 : ℝ), b p * f p) ≠ 0 := fun h0 => hf0 (L f hf h0)
  set c : ℝ := (∫ p in Ioi (0 : ℝ), b p * g p) / (∫ p in Ioi (0 : ℝ), b p * f p) with hc
  have happ : ∀ p, (g - c • f) p = g p - c * f p := fun p => by simp
  have hfixh : fixed K (g - c • f) := by
    intro q
    simp only [happ]
    have : (fun p => K q p * (g p - c * f p)) = fun p => K q p * g p - c * (K q p * f p) := by
      funext p; ring
    rw [this, integral_sub (hint g q) ((hint f q).const_mul c), integral_const_mul]
    rw [hg q, hf q]
  have hlamh : (∫ p in Ioi (0 : ℝ), b p * (g - c • f) p) = 0 := by
    simp only [happ]
    have : (fun p => b p * (g p - c * f p)) = fun p => b p * g p - c * (b p * f p) := by
      funext p; ring
    rw [this, integral_sub (hintb g) ((hintb f).const_mul c), integral_const_mul, hc]
    field_simp
    ring
  have h0 := L _ hfixh hlamh
  refine ⟨c, ?_⟩
  have := sub_eq_zero.1 h0
  exact this
